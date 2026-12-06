(function () {
  "use strict";

  /* Suite + Message Logger in one plugin (Revenge / Vendetta format).
     Loaded as: vendetta => { return <this file> }  so it must stay ONE expression. */

  var base = vendetta;
  var root = base.plugin.storage;
  var loadErrors = { logger: "", suite: "" };

  function jcopy(v) {
    try { return JSON.parse(JSON.stringify(v)); } catch (e) { return undefined; }
  }

  /* each part keeps its own settings under a prefix, so their "settings" keys cannot clash */
  function ns(prefix) {
    return new Proxy({}, {
      get: function (t, k) { return typeof k === "symbol" ? root[k] : root[prefix + k]; },
      set: function (t, k, v) { root[prefix + k] = v; return true; },
      has: function (t, k) { return (prefix + String(k)) in root; },
      deleteProperty: function (t, k) { delete root[prefix + String(k)]; return true; }
    });
  }

  /* one time: bring over data saved by the old separate plugins when it lives at the root of this plugin's storage */
  function migrate() {
    try {
      if (root.migratedV1) return;
      var s = root.settings;
      if (s && typeof s === "object") {
        var isSuite = s.activity !== undefined || s.rules !== undefined || s.autoReactEnabled !== undefined;
        if (isSuite && root["su:settings"] === undefined) {
          root["su:settings"] = jcopy(s);
        } else if (!isSuite && root["ml:settings"] === undefined) {
          root["ml:settings"] = jcopy(s);
          ["log", "lastEvents", "localEdits", "redTypes", "rendererInfo"].forEach(function (k) {
            if (root[k] !== undefined && root["ml:" + k] === undefined) root["ml:" + k] = jcopy(root[k]);
          });
        }
      }
      root.migratedV1 = true;
    } catch (e) {}
  }

  function sub(prefix) {
    var plugin = {};
    for (var k in base.plugin) plugin[k] = base.plugin[k];
    plugin.storage = ns(prefix);
    return Object.create(base, { plugin: { value: plugin, enumerable: true } });
  }

  migrate();

  var LOGGER = (function (vendetta) {
    return (function () {
  "use strict";

  /* Message Logger for Revenge (Vendetta-compatible plugin format).
     Loaded by Revenge as: vendetta => { return <this file> }
     so this file must stay ONE expression and must not start with a line comment. */

  var V = vendetta;
  var TAG = "[MessageLogger]";

  var DEFAULTS = {
    logDeleted: true,
    keepDeletedVisible: true,
    deletedStyle: "red",
    logEdited: true,
    showEditedInline: true,
    ignoreOwn: true,
    ignoreBots: false,
    longPressEdit: true,
    maxEntries: 500,
    debug: false
  };
  var RED_MARK = String.fromCharCode(8203, 8288, 8203);
  var RED_COLOR = "#ed4245";
  var RED_TOKEN = "text-feedback-critical";
  var RED_STYLE = { color: RED_COLOR };
  var MAX_CLEAN = 3000;
  var MAX_RAW = 2500;
  var MAX_DELETED_IDS = 5000;
  var MAX_HISTORY_PER_MESSAGE = 5;
  var MAX_LOCAL_EDITS = 200;
  var INLINE_PREVIEW_MAX = 280;
  var PERSIST_DELAY_MS = 1500;
  var MARK_TEXT = "deleted";
  var MARK_DELETED = "`" + MARK_TEXT + "`";
  var ANSI_RED = "\u001b[0;31m";
  var ANSI_RESET = "\u001b[0m";

  var storage = V.plugin.storage;
  var logger = V.logger;

  var MessageStore, ChannelStore, UserStore, FluxDispatcher, SelectedChannelStore;
  var entries = [];
  var localEdits = {};
  var commandDisposers = [];
  var clean = new Map();
  var history = new Map();
  var deletedIds = new Set();
  var timers = [];
  var persistTimer = null;
  var interceptor = null;
  var running = false;
  var sheetUnpatches = [];
  var redUnpatches = [];
  var rawCache = new Map();
  var redStats = { calls: 0, direct: 0, wrapper: 0, other: 0, anyMark: 0, joiner: 0, label: 0 };
  var sheetWarned = false;

  function log() {
    try {
      var args = [TAG];
      for (var i = 0; i < arguments.length; i++) args.push(arguments[i]);
      logger.log.apply(logger, args);
    } catch (e) {}
  }

  function S() {
    return storage.settings;
  }

  function ensureSettings() {
    if (!storage.settings || typeof storage.settings !== "object") storage.settings = {};
    var s = storage.settings;
    for (var k in DEFAULTS) {
      if (s[k] === undefined) s[k] = DEFAULTS[k];
    }
    if (s.styleV !== 2) {
      s.deletedStyle = "red";
      s.styleV = 2;
    }
  }

  function clip(str, n) {
    str = String(str == null ? "" : str);
    return str.length > n ? str.slice(0, n - 1) + "\u2026" : str;
  }

  function quote(text) {
    return String(text).split("\n").map(function (l) { return "> " + l; }).join("\n");
  }

  function fenceSafe(text) {
    return String(text).replace(/```/g, "`\u200B``");
  }

  function buildDeletedContent(base) {
    var style = S().deletedStyle;
    if (style === "red") {
      var shown = String(base || "").trim().replace(/~~/g, "~" + String.fromCharCode(8203) + "~");
      return RED_MARK + (shown ? "~~" + RED_MARK + shown + "~~\n" : "") + "-# " + RED_MARK + MARK_TEXT;
    }
    var lines = base ? fenceSafe(base).split("\n") : [];
    if (style === "diff") {
      lines = lines.map(function (l) { return "- " + l; });
      lines.push("- " + MARK_TEXT);
      return "```diff\n" + lines.join("\n") + "\n```";
    }
    if (style === "ansi") {
      lines = lines.map(function (l) { return ANSI_RED + l + ANSI_RESET; });
      lines.push(ANSI_RED + MARK_TEXT + ANSI_RESET);
      return "```ansi\n" + lines.join("\n") + "\n```";
    }
    return base ? base + "\n\n" + MARK_DELETED : MARK_DELETED;
  }

  function inspectRenderer() {
    var root = typeof window !== "undefined" ? window : globalThis;
    var find = root.bunny && root.bunny.metro && root.bunny.metro.findByFilePath;
    if (typeof find !== "function") return "bunny.metro.findByFilePath is not available";
    var base = "modules/messages/native/renderer/";
    var files = ["resolveMessageContentColors.tsx", "createMessageContent.tsx", "MessageWithContent.tsx", "RowGenerator.tsx", "RowGeneratorStyleSheet.tsx"];
    var out = [];
    files.forEach(function (f) {
      [false, true].forEach(function (flag) {
        var head = f + (flag ? " [default]" : " [exports]") + ": ";
        try {
          var m = find(base + f, flag);
          if (m == null) { out.push(head + "not found"); return; }
          if (typeof m === "function") { out.push(head + "function " + (m.name || "anonymous") + " length=" + m.length); return; }
          var keys = Object.keys(m).slice(0, 40).map(function (k) {
            var v;
            try { v = m[k]; } catch (e) { return k + ":?"; }
            return k + ":" + (typeof v === "function" ? "fn(" + v.length + ")" : typeof v);
          });
          out.push(head + typeof m + " {" + keys.join(", ") + "}");
        } catch (e) {
          out.push(head + "error " + e);
        }
      });
    });
    return out.join("\n");
  }

  function buildEditedContent(next, previous, count) {
    var label = "\u270F\uFE0F **edited" + (count > 1 ? " \u00D7" + count : "") + "** \u2014 before:";
    var prev = clip(previous, INLINE_PREVIEW_MAX);
    if (!prev) prev = "*(empty)*";
    return next + "\n\n" + quote(label + "\n" + prev);
  }

  function lruSet(map, key, value, cap) {
    if (map.has(key)) map.delete(key);
    map.set(key, value);
    if (map.size > cap) map.delete(map.keys().next().value);
  }

  function rememberDeleted(id) {
    if (deletedIds.has(id)) deletedIds.delete(id);
    deletedIds.add(id);
    if (deletedIds.size > MAX_DELETED_IDS) deletedIds.delete(deletedIds.values().next().value);
  }

  function currentUserId() {
    try {
      var u = UserStore.getCurrentUser && UserStore.getCurrentUser();
      return u ? u.id : null;
    } catch (e) {
      return null;
    }
  }

  function authorOf(msg) {
    var a = msg && msg.author;
    var id = a && a.id;
    var name = a && (a.globalName || a.global_name || a.username);
    if (!name && id) {
      try {
        var u = UserStore.getUser(id);
        name = u && (u.globalName || u.global_name || u.username);
      } catch (e) {}
    }
    return { id: id || null, name: name || id || "unknown", bot: Boolean(a && a.bot) };
  }

  function channelNameOf(channelId) {
    try {
      var c = ChannelStore.getChannel(channelId);
      if (!c) return String(channelId);
      if (c.name) return "#" + c.name;
      return "DM";
    } catch (e) {
      return String(channelId);
    }
  }

  function attachmentsOf(msg) {
    var out = [];
    var list = msg && msg.attachments;
    if (list && typeof list.length === "number") {
      for (var i = 0; i < list.length && i < 20; i++) {
        var a = list[i];
        if (a) out.push({ name: a.filename || a.name || "file", url: a.url || a.proxy_url || "" });
      }
    }
    return out;
  }

  function shouldIgnore(author) {
    var s = S();
    if (s.ignoreOwn && author.id && author.id === currentUserId()) return true;
    if (s.ignoreBots && author.bot) return true;
    return false;
  }

  function trimEntries() {
    var max = Number(S().maxEntries) || DEFAULTS.maxEntries;
    if (entries.length > max) entries.splice(0, entries.length - max);
  }

  function persistNow() {
    if (persistTimer != null) {
      clearTimeout(persistTimer);
      persistTimer = null;
    }
    try {
      storage.log = entries.slice();
    } catch (e) {
      logger.error(TAG + " failed to persist log", e);
    }
  }

  function schedulePersist() {
    if (persistTimer != null) return;
    persistTimer = setTimeout(function () {
      persistTimer = null;
      persistNow();
    }, PERSIST_DELAY_MS);
  }

  function pushEntry(entry) {
    entries.push(entry);
    trimEntries();
    schedulePersist();
  }

  function noteEvent(type, payload) {
    if (!S().debug) return;
    try {
      var keys = Object.keys(payload || {}).join(",");
      var mkeys = payload && payload.message ? Object.keys(payload.message).join(",") : "";
      var line = new Date().toISOString() + " " + type + " keys[" + keys + "]" + (mkeys ? " message[" + mkeys + "]" : "");
      var list = storage.lastEvents && typeof storage.lastEvents.length === "number"
        ? JSON.parse(JSON.stringify(storage.lastEvents)) : [];
      list.push(line);
      while (list.length > 8) list.shift();
      storage.lastEvents = list;
      log(line);
    } catch (e) {}
  }

  function isoOf(t) {
    try {
      if (!t) return null;
      var ms = typeof t === "string" ? Date.parse(t) : Number(t.valueOf ? t.valueOf() : t);
      return isFinite(ms) ? new Date(ms).toISOString() : null;
    } catch (e) {
      return null;
    }
  }

  function cacheRaw(m) {
    try {
      if (!m || !m.id || !m.channel_id || !m.author) return;
      lruSet(rawCache, m.id, Object.assign({}, m), MAX_RAW);
    } catch (e) {}
  }

  function cacheRawMerge(m) {
    try {
      if (!m || !m.id) return;
      var old = rawCache.get(m.id);
      if (m.author && m.channel_id) cacheRaw(m);
      else if (old) lruSet(rawCache, m.id, Object.assign({}, old, m), MAX_RAW);
    } catch (e) {}
  }

  function cacheRawList(list) {
    if (!list || typeof list.length !== "number") return;
    for (var i = 0; i < list.length; i++) cacheRaw(list[i]);
  }

  function rawAuthorOf(a) {
    var out = {
      id: a.id,
      username: a.username,
      discriminator: a.discriminator != null ? a.discriminator : "0",
      avatar: a.avatar != null ? a.avatar : null,
      global_name: a.globalName != null ? a.globalName : (a.global_name != null ? a.global_name : null),
      bot: Boolean(a.bot),
      public_flags: a.publicFlags != null ? a.publicFlags : (a.public_flags || 0)
    };
    var deco = a.avatarDecorationData != null ? a.avatarDecorationData : a.avatar_decoration_data;
    if (deco) out.avatar_decoration_data = deco;
    return out;
  }

  function buildFullMessage(channelId, id, patch) {
    var out;
    var base = rawCache.get(id);
    if (base) {
      out = Object.assign({}, base);
    } else {
      var msg = MessageStore.getMessage(channelId, id);
      if (!msg || !msg.author || msg.author.id == null) return null;
      var guildId = guildOf(channelId);
      out = {
        id: id,
        channel_id: channelId,
        author: rawAuthorOf(msg.author),
        content: typeof msg.content === "string" ? msg.content : "",
        timestamp: isoOf(msg.timestamp),
        edited_timestamp: isoOf(msg.editedTimestamp || msg.edited_timestamp),
        type: msg.type || 0,
        flags: msg.flags || 0,
        tts: Boolean(msg.tts),
        mention_everyone: Boolean(msg.mentionEveryone),
        mention_roles: msg.mentionRoles || [],
        mentions: [],
        pinned: Boolean(msg.pinned),
        attachments: msg.attachments || [],
        embeds: msg.embeds || []
      };
      if (guildId) out.guild_id = guildId;
    }
    if (!out.timestamp) return null;
    for (var k in patch) out[k] = patch[k];
    return out;
  }

  function stampOf(channelId, id) {
    try {
      var m = MessageStore.getMessage(channelId, id);
      var t = m && m.timestamp;
      if (!t) return null;
      var ms = typeof t === "string" ? Date.parse(t) : Number(t.valueOf ? t.valueOf() : t);
      return isFinite(ms) ? new Date(ms).toISOString() : null;
    } catch (e) {
      return null;
    }
  }

  function withStamp(m) {
    var ts = stampOf(m.channel_id, m.id);
    if (ts) m.timestamp = ts;
    return m;
  }

  function dispatchLater(action) {
    action.__mlSelf = true;
    var t = setTimeout(function () {
      var i = timers.indexOf(t);
      if (i !== -1) timers.splice(i, 1);
      if (!running) return;
      try {
        FluxDispatcher.dispatch(action);
      } catch (e) {
        logger.error(TAG + " dispatch failed", e);
      }
    }, 0);
    timers.push(t);
  }

  function toast(msg) {
    try { V.ui.toasts.showToast(msg); } catch (e) {}
  }

  function decorate(id, real) {
    var s = S();
    var hist = history.get(id);
    if (deletedIds.has(id) && s.keepDeletedVisible) return buildDeletedContent(real);
    if (s.showEditedInline && hist && hist.length) return buildEditedContent(real, hist[hist.length - 1], hist.length);
    return real;
  }

  function editedTsOf(msg) {
    try {
      var t = msg && (msg.editedTimestamp || msg.edited_timestamp);
      if (!t) return null;
      var d = new Date(t.valueOf ? t.valueOf() : t);
      return isNaN(d.getTime()) ? null : d.toISOString();
    } catch (e) {
      return null;
    }
  }

  function guildOf(channelId) {
    try {
      var c = ChannelStore.getChannel(channelId);
      return (c && (c.guild_id || c.guildId)) || null;
    } catch (e) {
      return null;
    }
  }

  function hasLocalEdits() {
    for (var k in localEdits) return true;
    return false;
  }

  function persistLocal() {
    try {
      storage.localEdits = JSON.parse(JSON.stringify(localEdits));
    } catch (e) {
      logger.error(TAG + " failed to persist local edits", e);
    }
  }

  function loadLocalEdits() {
    try {
      var saved = storage.localEdits;
      localEdits = saved && typeof saved === "object" ? JSON.parse(JSON.stringify(saved)) : {};
    } catch (e) {
      localEdits = {};
    }
  }

  function trimLocalEdits() {
    var ids = Object.keys(localEdits);
    if (ids.length <= MAX_LOCAL_EDITS) return;
    ids.sort(function (a, b) { return localEdits[a].at - localEdits[b].at; });
    for (var i = 0; i < ids.length - MAX_LOCAL_EDITS; i++) delete localEdits[ids[i]];
  }

  function recentMessages(channelId, limit) {
    try {
      var cm = MessageStore.getMessages && MessageStore.getMessages(channelId);
      var arr = cm && (typeof cm.toArray === "function" ? cm.toArray() : cm._array);
      if (!arr || typeof arr.length !== "number") return [];
      return Array.prototype.slice.call(arr, -limit).reverse();
    } catch (e) {
      return [];
    }
  }

  function openChannelId() {
    try {
      return SelectedChannelStore && SelectedChannelStore.getChannelId ? SelectedChannelStore.getChannelId() : null;
    } catch (e) {
      return null;
    }
  }

  function stripRedDecoration(s) {
    if (typeof s !== "string" || s.indexOf(RED_MARK) !== 0) return s;
    var t = s.split(RED_MARK).join("");
    var tail = "\n-# " + MARK_TEXT;
    if (t.length >= tail.length && t.lastIndexOf(tail) === t.length - tail.length) t = t.slice(0, t.length - tail.length);
    else if (t === "-# " + MARK_TEXT) t = "";
    if (t.length >= 4 && t.slice(0, 2) === "~~" && t.slice(-2) === "~~") t = t.slice(2, -2);
    return t.split("~" + String.fromCharCode(8203) + "~").join("~~");
  }

  function currentText(msg) {
    var le = localEdits[msg.id];
    if (le) return le.text;
    if (clean.has(msg.id)) return clean.get(msg.id);
    return typeof msg.content === "string" ? stripRedDecoration(msg.content) : "";
  }

  function applyLocalEdit(channelId, id, text, showTag) {
    text = String(text == null ? "" : text);
    if (!text.trim()) return { ok: false, reason: "Text is empty" };
    var msg = MessageStore.getMessage(channelId, id);
    if (!msg) return { ok: false, reason: "Message not found (is it still loaded?)" };
    var full = buildFullMessage(channelId, id, {});
    if (!full) return { ok: false, reason: "Message data not available yet, reopen the channel and try again" };
    var prev = localEdits[id];
    var original = prev ? prev.original : (clean.has(id) ? clean.get(id) : (typeof msg.content === "string" ? msg.content : ""));
    var origEdited = prev ? prev.origEdited : editedTsOf(msg);
    var guildId = guildOf(channelId);
    var e = {
      id: id,
      channelId: channelId,
      guildId: guildId,
      channelName: channelNameOf(channelId),
      authorName: authorOf(msg).name,
      original: original,
      origEdited: origEdited,
      text: text,
      editedAt: new Date().toISOString(),
      tag: showTag !== false,
      at: Date.now()
    };
    localEdits[id] = e;
    trimLocalEdits();
    lruSet(clean, id, original, MAX_CLEAN);
    persistLocal();
    full.content = deletedIds.has(id) && S().keepDeletedVisible ? buildDeletedContent(text) : text;
    full.edited_timestamp = editStampOf(e);
    dispatchLater({ type: "MESSAGE_UPDATE", guildId: guildId, message: full });
    return { ok: true };
  }

  function revertLocalEdit(id) {
    var e = localEdits[id];
    if (!e) return false;
    delete localEdits[id];
    persistLocal();
    lruSet(clean, id, e.original, MAX_CLEAN);
    var back = buildFullMessage(e.channelId, id, { content: decorate(id, e.original), edited_timestamp: e.origEdited });
    if (back) dispatchLater({ type: "MESSAGE_UPDATE", guildId: e.guildId, message: back });
    return true;
  }

  function editStampOf(le) {
    return le.tag === false ? (le.origEdited || null) : le.editedAt;
  }

  function applyLocalToRaw(m) {
    if (!m || !m.id) return;
    var le = localEdits[m.id];
    if (!le || typeof m.content !== "string") return;
    if (m.content !== le.text) {
      le.original = m.content;
      le.origEdited = m.edited_timestamp || null;
      lruSet(clean, m.id, m.content, MAX_CLEAN);
      m.content = le.text;
      persistLocal();
    }
    if (!m.edited_timestamp) m.edited_timestamp = editStampOf(le);
  }

  function applyLocalToList(list) {
    if (!list || typeof list.length !== "number") return;
    for (var i = 0; i < list.length; i++) applyLocalToRaw(list[i]);
  }

  function markedString(s) {
    return typeof s === "string" && s.length >= RED_MARK.length && s.indexOf(RED_MARK) === 0;
  }

  function directMarker(ch) {
    if (typeof ch === "string") return markedString(ch);
    if (Array.isArray(ch)) {
      for (var i = 0; i < ch.length && i < 4; i++) {
        if (typeof ch[i] === "string") return markedString(ch[i]);
        if (ch[i] != null && ch[i] !== false && ch[i] !== "") return false;
      }
    }
    return false;
  }

  function deepMarker(ch, depth) {
    if (ch == null || depth < 0) return false;
    if (typeof ch === "string") return markedString(ch);
    if (Array.isArray(ch)) {
      for (var i = 0; i < ch.length && i < 4; i++) {
        if (ch[i] == null || ch[i] === false || ch[i] === "") continue;
        return deepMarker(ch[i], depth - 1);
      }
      return false;
    }
    if (typeof ch === "object" && ch.props) return deepMarker(ch.props.children, depth - 1);
    return false;
  }

  function typeNameOf(t) {
    try {
      if (typeof t === "string") return t;
      if (typeof t === "function") return t.displayName || t.name || "fn";
      if (t && typeof t === "object") {
        return t.displayName || (t.render && (t.render.displayName || t.render.name)) || (t.type && (t.type.displayName || t.type.name)) || "obj";
      }
    } catch (e) {}
    return "?";
  }

  function noteRedType(t, how, props) {
    try {
      var keys = "";
      try { keys = Object.keys(props || {}).slice(0, 8).join(","); } catch (e) {}
      var label = how + ":" + typeNameOf(t) + "{" + keys + "}";
      var list = storage.redTypes && typeof storage.redTypes.length === "number" ? JSON.parse(JSON.stringify(storage.redTypes)) : [];
      if (list.indexOf(label) !== -1) return;
      list.push(label);
      if (list.length > 14) list.shift();
      storage.redTypes = list;
    } catch (e) {}
  }

  function alreadyRed(style) {
    return Array.isArray(style) && style.length > 0 && style[style.length - 1] === RED_STYLE;
  }

  function paintTree(node, depth, textLike) {
    if (node == null || typeof node !== "object" || depth < 0) return node;
    if (Array.isArray(node)) {
      var changed = false;
      var out = node.map(function (c) {
        var r = paintTree(c, depth - 1, textLike);
        if (r !== c) changed = true;
        return r;
      });
      return changed ? out : node;
    }
    if (!node.props) return node;
    var props = node.props;
    var kids = paintTree(props.children, depth - 1, textLike);
    var textual = textLike(node.type) || typeof props.color === "string";
    if (!textual && kids === props.children) return node;
    var np = Object.assign({}, props);
    if (kids !== props.children) np.children = kids;
    if (textual && !alreadyRed(np.style)) {
      np.style = [np.style, RED_STYLE];
      if (typeof props.color === "string") np.color = RED_TOKEN;
    }
    return Object.assign({}, node, { props: np });
  }

  var WORD_JOINER = String.fromCharCode(8288);

  function diagScan(ch, ret) {
    var arr = Array.isArray(ch) ? ch : [ch];
    for (var i = 0; i < arr.length && i < 8; i++) {
      var c = arr[i];
      if (typeof c !== "string") continue;
      if (c.indexOf(RED_MARK) !== -1) { redStats.anyMark++; noteRedType(ret.type, "mark", ret.props); }
      else if (c.indexOf(WORD_JOINER) !== -1) { redStats.joiner++; noteRedType(ret.type, "joiner", ret.props); }
      else if (c === MARK_TEXT) { redStats.label++; noteRedType(ret.type, "label", ret.props); }
    }
  }

  function patchRedText() {
    var RN = V.metro.common.ReactNative;
    var React = V.metro.common.React;
    if (!V.patcher || typeof V.patcher.after !== "function") { log("red text: patcher not available"); return; }

    function isTextLike(t) {
      if (RN && t === RN.Text) return true;
      var n = typeNameOf(t);
      return n === "Text" || n === "RCTText" || /Text$/.test(n);
    }

    function hook(args, ret) {
      try {
        if (S().deletedStyle !== "red") return;
        redStats.calls++;
        if (!ret || typeof ret !== "object" || !ret.props) return;
        var ch = ret.props.children;
        if (ch == null || typeof ch === "number" || typeof ch === "boolean") return;
        diagScan(ch, ret);
        var how = null;
        if (directMarker(ch)) how = "direct";
        else if (deepMarker(ch, 3)) how = "wrapper";
        else if (S().debug && deepMarker(ch, 5)) how = "other";
        if (!how) return;
        redStats[how]++;
        noteRedType(ret.type, how, ret.props);
        if (how === "other") return;
        if (how === "wrapper") {
          var painted = paintTree(ret, 8, isTextLike);
          return painted === ret ? undefined : painted;
        }
        if (alreadyRed(ret.props.style)) return;
        var style = [ret.props.style, RED_STYLE];
        var tokenColor = typeof ret.props.color === "string";
        if (!Object.isFrozen(ret.props)) {
          ret.props.style = style;
          if (tokenColor) ret.props.color = RED_TOKEN;
          return;
        }
        var props = Object.assign({}, ret.props, { style: style });
        if (tokenColor) props.color = RED_TOKEN;
        return Object.assign({}, ret, { props: props });
      } catch (e) {}
    }

    var runtime = V.metro.findByProps("jsx", "jsxs");
    if (runtime) {
      if (typeof runtime.jsx === "function") redUnpatches.push(V.patcher.after("jsx", runtime, hook));
      if (typeof runtime.jsxs === "function") redUnpatches.push(V.patcher.after("jsxs", runtime, hook));
    } else {
      log("red text: jsx runtime not found");
    }
    if (React && typeof React.createElement === "function") redUnpatches.push(V.patcher.after("createElement", React, hook));
    log("red text hooks installed: " + redUnpatches.length);
  }

  function isRowLike(x) {
    return Boolean(x && typeof x === "object" && x.props && (typeof x.props.onPress === "function" || typeof x.props.label === "string"));
  }

  function findRowList(node, depth) {
    if (!node || typeof node !== "object" || depth > 18) return null;
    if (Array.isArray(node)) {
      var n = 0;
      for (var i = 0; i < node.length; i++) if (isRowLike(node[i])) n++;
      if (n >= 2) return node;
      for (var j = 0; j < node.length; j++) {
        var r = findRowList(node[j], depth + 1);
        if (r) return r;
      }
      return null;
    }
    return node.props ? findRowList(node.props.children, depth + 1) : null;
  }

  function openEditPrompt(channelId, id) {
    var msg = MessageStore.getMessage(channelId, id);
    if (!msg) { toast("Message not found"); return; }
    var RN = V.metro.common.ReactNative;
    var NativeAlert = RN && RN.Alert;
    if (!NativeAlert || typeof NativeAlert.prompt !== "function") { toast("No input dialog here, use /localedit or the plugin settings"); return; }
    NativeAlert.prompt(
      "Edit message (this device only)",
      null,
      [
        { text: "Cancel", style: "cancel" },
        {
          text: "Save, show (edited)",
          onPress: function (value) {
            try {
              var res = applyLocalEdit(channelId, id, value, true);
              toast(res.ok ? "Edited on this device only" : res.reason);
            } catch (e) {
              logger.error(TAG + " local edit failed", e);
            }
          }
        },
        {
          text: "Save, hide (edited)",
          onPress: function (value) {
            try {
              var res = applyLocalEdit(channelId, id, value, false);
              toast(res.ok ? "Edited on this device only" : res.reason);
            } catch (e) {
              logger.error(TAG + " local edit failed", e);
            }
          }
        }
      ],
      "plain-text",
      currentText(msg)
    );
  }

  function injectRows(tree, message, sheet) {
    var rows = findRowList(tree, 0);
    if (!rows) {
      if (!sheetWarned) {
        sheetWarned = true;
        toast("Message Logger: could not find the action list, use /localedit");
        log("long-press: no row list found in the action sheet tree");
      }
      return;
    }
    for (var k = 0; k < rows.length; k++) if (rows[k] && rows[k].key === "ml-local-edit") return;
    var sample = null;
    for (var q = 0; q < rows.length; q++) if (isRowLike(rows[q])) { sample = rows[q]; break; }
    if (!sample) return;
    var React = V.metro.common.React;
    var channelId = message.channel_id || message.channelId;
    var id = message.id;

    function make(key, label, onPress) {
      var props = Object.assign({}, sample.props, { label: label, onPress: onPress, key: key });
      delete props.destructive;
      delete props.variant;
      return React.createElement(sample.type, props);
    }

    var extra = [make("ml-local-edit", "Edit message (local)", function () {
      try { sheet.hideActionSheet(); } catch (e) {}
      var t = setTimeout(function () {
        try { openEditPrompt(channelId, id); } catch (err) { logger.error(TAG + " edit prompt failed", err); }
      }, 300);
      timers.push(t);
    })];
    if (localEdits[id]) {
      extra.push(make("ml-local-revert", "Undo local edit", function () {
        try { sheet.hideActionSheet(); } catch (e) {}
        toast(revertLocalEdit(id) ? "Reverted" : "That message has no local edit");
      }));
    }
    rows.splice.apply(rows, [Math.min(1, rows.length), 0].concat(extra));
  }

  function patchLongPress() {
    var sheet = V.metro.findByProps("openLazy", "hideActionSheet");
    if (!sheet || typeof sheet.openLazy !== "function") { log("long-press: action sheet module not found"); return; }
    if (!V.patcher || typeof V.patcher.before !== "function" || typeof V.patcher.after !== "function") { log("long-press: patcher not available"); return; }
    var patched = [];
    sheetUnpatches.push(V.patcher.before("openLazy", sheet, function (args) {
      try {
        if (!S().longPressEdit) return;
        var lazy = args[0];
        if (args[1] !== "MessageLongPressActionSheet" || !lazy || typeof lazy.then !== "function") return;
        lazy.then(function (mod) {
          try {
            if (!mod || typeof mod.default !== "function" || patched.indexOf(mod) !== -1) return;
            patched.push(mod);
            sheetUnpatches.push(V.patcher.after("default", mod, function (callArgs, tree) {
              try {
                if (!S().longPressEdit) return;
                var props = callArgs && callArgs[0];
                var message = props && props.message;
                if (!message || !message.id) return;
                var me = UserStore.getCurrentUser && UserStore.getCurrentUser();
                var author = message.author;
                if (me && author && me.id === author.id) return;
                injectRows(tree, message, sheet);
              } catch (e) {
                logger.error(TAG + " long-press inject failed", e);
              }
            }));
          } catch (e) {
            logger.error(TAG + " long-press patch failed", e);
          }
        });
      } catch (e) {
        logger.error(TAG + " long-press hook failed", e);
      }
    }));
    log("long-press edit entry installed");
  }

  function registerCommands() {
    var reg = V.commands && V.commands.registerCommand;
    if (typeof reg !== "function") {
      log("commands API not available; /localedit not registered");
      return;
    }

    function argOf(args, name) {
      if (!args || typeof args.length !== "number") return undefined;
      for (var i = 0; i < args.length; i++) if (args[i] && args[i].name === name) return args[i].value;
      return undefined;
    }

    function targetFrom(args, ctx) {
      var channelId = ctx && ctx.channel && ctx.channel.id;
      if (!channelId) { toast("No channel context"); return null; }
      var raw = argOf(args, "n");
      var n = raw == null || raw === "" ? 1 : parseInt(raw, 10);
      if (!(n >= 1 && n <= 50)) { toast("n must be between 1 and 50"); return null; }
      var list = recentMessages(channelId, n);
      if (list.length < n) { toast("Only " + list.length + " messages are loaded in this channel"); return null; }
      return { channelId: channelId, msg: list[n - 1] };
    }

    commandDisposers.push(reg({
      name: "localedit",
      description: "Edit a message visually, on this device only (n = 1 is the newest message)",
      options: [
        { name: "text", description: "New text to show", type: 3, required: true },
        { name: "n", description: "Which message, counting up from the newest (default 1)", type: 4, required: false },
        { name: "tag", description: "Show the (edited) tag (default true)", type: 5, required: false }
      ],
      execute: function (args, ctx) {
        try {
          var t = targetFrom(args, ctx);
          if (!t) return;
          var tagArg = argOf(args, "tag");
          var res = applyLocalEdit(t.channelId, t.msg.id, argOf(args, "text"), !(tagArg === false || tagArg === "false"));
          toast(res.ok ? "Edited on this device only" : res.reason);
        } catch (e) {
          logger.error(TAG + " /localedit failed", e);
        }
      }
    }));

    commandDisposers.push(reg({
      name: "localrevert",
      description: "Undo a visual-only edit made with /localedit (n = 1 is the newest message)",
      options: [
        { name: "n", description: "Which message, counting up from the newest (default 1)", type: 4, required: false }
      ],
      execute: function (args, ctx) {
        try {
          var t = targetFrom(args, ctx);
          if (!t) return;
          toast(revertLocalEdit(t.msg.id) ? "Reverted" : "That message has no local edit");
        } catch (e) {
          logger.error(TAG + " /localrevert failed", e);
        }
      }
    }));
  }

  function preserveDeleted(channelId, guildId, id, msg) {
    var author = authorOf(msg);
    if (shouldIgnore(author)) return false;
    var s = S();
    var base = clean.has(id) ? clean.get(id) : (typeof msg.content === "string" ? msg.content : "");

    if (s.logDeleted) {
      pushEntry({
        kind: "deleted",
        id: id,
        channelId: channelId,
        guildId: guildId || null,
        channelName: channelNameOf(channelId),
        authorId: author.id,
        authorName: author.name,
        content: base,
        attachments: attachmentsOf(msg),
        at: Date.now()
      });
    }

    if (!s.keepDeletedVisible) return false;

    rememberDeleted(id);
    var marked = buildFullMessage(channelId, id, { content: buildDeletedContent(localEdits[id] ? localEdits[id].text : base) });
    if (marked) dispatchLater({ type: "MESSAGE_UPDATE", guildId: guildId, message: marked });
    else log("could not build a full message for " + id + ", keeping it unmarked");
    return true;
  }

  function onDelete(p) {
    var id = p.id;
    var channelId = p.channelId;
    if (!id || !channelId) return false;
    if (deletedIds.has(id)) return Boolean(S().keepDeletedVisible);
    var msg = MessageStore.getMessage(channelId, id);
    if (!msg) return false;
    return preserveDeleted(channelId, p.guildId, id, msg);
  }

  function onDeleteBulk(p) {
    var ids = p.ids;
    var channelId = p.channelId;
    if (!ids || typeof ids.length !== "number" || !channelId) return false;
    var remaining = [];
    for (var i = 0; i < ids.length; i++) {
      var id = ids[i];
      if (deletedIds.has(id)) continue;
      var msg = MessageStore.getMessage(channelId, id);
      if (!msg || !preserveDeleted(channelId, p.guildId, id, msg)) remaining.push(id);
    }
    if (remaining.length === 0) return true;
    if (remaining.length !== ids.length) p.ids = remaining;
    return false;
  }

  function onUpdate(p) {
    var m = p.message;
    if (!m || !m.id || !m.channel_id || typeof m.content !== "string") return false;
    var id = m.id;
    var old = MessageStore.getMessage(m.channel_id, id);
    if (!old) return false;

    var le = localEdits[id];
    var author = authorOf(old);
    var ignored = shouldIgnore(author);
    if (ignored && !le) return false;

    var s = S();
    var base = clean.has(id) ? clean.get(id) : (typeof old.content === "string" ? old.content : "");
    var next = m.content;
    var hist = history.get(id);

    if (!ignored && m.edited_timestamp && base !== next) {
      if (s.logEdited) {
        pushEntry({
          kind: "edited",
          id: id,
          channelId: m.channel_id,
          guildId: m.guild_id || p.guildId || null,
          channelName: channelNameOf(m.channel_id),
          authorId: author.id,
          authorName: author.name,
          before: base,
          after: next,
          at: Date.now()
        });
      }
      hist = hist || [];
      hist.push(base);
      if (hist.length > MAX_HISTORY_PER_MESSAGE) hist.shift();
      lruSet(history, id, hist, MAX_CLEAN);
    }

    lruSet(clean, id, next, MAX_CLEAN);

    var out;
    if (le) {
      if (base !== next) {
        le.original = next;
        le.origEdited = m.edited_timestamp || le.origEdited || null;
        persistLocal();
      }
      if (!m.edited_timestamp) m.edited_timestamp = editStampOf(le);
      out = deletedIds.has(id) && s.keepDeletedVisible ? buildDeletedContent(le.text) : le.text;
    } else {
      out = decorate(id, next);
    }
    if (out !== next) m.content = out;
    return false;
  }

  function createInterceptor() {
    return function (payload) {
      try {
        if (!payload || payload.__mlSelf) return false;
        switch (payload.type) {
          case "MESSAGE_DELETE":
            noteEvent("MESSAGE_DELETE", payload);
            return onDelete(payload);
          case "MESSAGE_DELETE_BULK":
            noteEvent("MESSAGE_DELETE_BULK", payload);
            return onDeleteBulk(payload);
          case "MESSAGE_UPDATE":
            cacheRawMerge(payload.message);
            if (payload.message && typeof payload.message.content === "string") noteEvent("MESSAGE_UPDATE", payload);
            return onUpdate(payload);
          case "MESSAGE_CREATE":
            cacheRaw(payload.message);
            if (hasLocalEdits()) applyLocalToRaw(payload.message);
            return false;
          case "LOAD_MESSAGES_SUCCESS":
            cacheRawList(payload.messages);
            if (hasLocalEdits()) applyLocalToList(payload.messages);
            return false;
        }
      } catch (e) {
        logger.error(TAG + " interceptor error", e);
      }
      return false;
    };
  }

  function loadSavedLog() {
    try {
      var saved = storage.log;
      if (saved && typeof saved.length === "number") {
        entries = JSON.parse(JSON.stringify(saved));
        trimEntries();
      }
    } catch (e) {
      entries = [];
    }
  }

  function formatEntry(e) {
    var head = (e.kind === "deleted" ? "[DELETED] " : "[EDITED] ") + e.authorName + " in " + e.channelName + " @ " + new Date(e.at).toLocaleString();
    if (e.kind === "deleted") {
      var att = e.attachments && e.attachments.length ? "\n" + e.attachments.map(function (a) { return a.name + (a.url ? " " + a.url : ""); }).join("\n") : "";
      return head + "\n" + (e.content || "(no text)") + att;
    }
    return head + "\nBefore: " + (e.before || "(empty)") + "\nAfter: " + (e.after || "(empty)");
  }

  function SettingsPage() {
    var React = V.metro.common.React;
    var RN = V.metro.common.ReactNative;
    var h = React.createElement;
    V.storage.useProxy(storage);

    var qState = React.useState("");
    var query = qState[0];
    var setQuery = qState[1];
    var limState = React.useState(40);
    var limit = limState[0];
    var setLimit = limState[1];
    var filterState = React.useState("all");
    var filter = filterState[0];
    var setFilter = filterState[1];
    var selState = React.useState(null);
    var selectedId = selState[0];
    var setSelected = selState[1];
    var draftState = React.useState("");
    var draft = draftState[0];
    var setDraft = draftState[1];
    var tickState = React.useState(0);
    var tick = tickState[0];
    var setTick = tickState[1];

    var SC = (V.ui && V.ui.semanticColors) || {};
    var styles = V.metro.common.stylesheet.createThemedStyleSheet({
      page: { padding: 12, paddingBottom: 40 },
      card: { backgroundColor: SC.BACKGROUND_SECONDARY, borderRadius: 10, padding: 12, marginBottom: 10 },
      title: { color: SC.HEADER_PRIMARY, fontSize: 16, fontWeight: "700", marginBottom: 8 },
      label: { color: SC.TEXT_NORMAL, fontSize: 15, fontWeight: "600" },
      desc: { color: SC.TEXT_MUTED, fontSize: 12, marginTop: 2 },
      text: { color: SC.TEXT_NORMAL, fontSize: 14 },
      muted: { color: SC.TEXT_MUTED, fontSize: 12 },
      row: { flexDirection: "row", alignItems: "center", justifyContent: "space-between", paddingVertical: 8 },
      rowText: { flex: 1, paddingRight: 12 },
      input: { color: SC.TEXT_NORMAL, backgroundColor: SC.BACKGROUND_TERTIARY, borderRadius: 8, paddingHorizontal: 10, paddingVertical: 8, marginBottom: 8 },
      btnRow: { flexDirection: "row", flexWrap: "wrap" },
      btn: { backgroundColor: SC.BACKGROUND_TERTIARY, borderRadius: 8, paddingHorizontal: 12, paddingVertical: 8, marginRight: 8, marginBottom: 8 },
      btnOn: { backgroundColor: "#5865f2" },
      btnText: { color: SC.TEXT_NORMAL, fontSize: 13, fontWeight: "600" },
      badge: { fontSize: 11, fontWeight: "800", marginRight: 6 }
    });

    var s = S();

    function Toggle(key, label, desc) {
      return h(RN.View, { key: key, style: styles.row },
        h(RN.View, { style: styles.rowText },
          h(RN.Text, { style: styles.label }, label),
          desc ? h(RN.Text, { style: styles.desc }, desc) : null),
        h(RN.Switch, { value: Boolean(s[key]), onValueChange: function (v) { storage.settings[key] = v; } }));
    }

    function Btn(label, onPress, on) {
      return h(RN.TouchableOpacity, { key: label, style: [styles.btn, on ? styles.btnOn : null], onPress: onPress },
        h(RN.Text, { style: styles.btnText }, label));
    }

    function toast(msg) {
      try { V.ui.toasts.showToast(msg); } catch (e) {}
    }

    var q = query.trim().toLowerCase();
    var visible = entries.slice().reverse().filter(function (e) {
      if (filter !== "all" && e.kind !== filter) return false;
      if (!q) return true;
      var hay = [e.authorName, e.channelName, e.content, e.before, e.after].join("\n").toLowerCase();
      return hay.indexOf(q) !== -1;
    });

    var cards = visible.slice(0, limit).map(function (e, i) {
      var isDel = e.kind === "deleted";
      var body = isDel
        ? [h(RN.Text, { key: "c", style: styles.text, selectable: true }, e.content || "(no text)")]
        : [
          h(RN.Text, { key: "b", style: styles.muted }, "Before"),
          h(RN.Text, { key: "bt", style: styles.text, selectable: true }, e.before || "(empty)"),
          h(RN.Text, { key: "a", style: [styles.muted, { marginTop: 6 }] }, "After"),
          h(RN.Text, { key: "at", style: styles.text, selectable: true }, e.after || "(empty)")
        ];
      if (isDel && e.attachments && e.attachments.length) {
        body.push(h(RN.Text, { key: "att", style: [styles.muted, { marginTop: 6 }], selectable: true },
          e.attachments.map(function (a) { return a.name + (a.url ? "\n" + a.url : ""); }).join("\n")));
      }
      return h(RN.TouchableOpacity, {
        key: e.kind + ":" + e.id + ":" + e.at + ":" + i,
        style: styles.card,
        onPress: function () {
          try { V.metro.common.clipboard.setString(formatEntry(e)); toast("Copied"); } catch (err) {}
        }
      },
        h(RN.View, { style: { flexDirection: "row", marginBottom: 4 } },
          h(RN.Text, { style: [styles.badge, { color: isDel ? "#ed4245" : "#faa61a" }] }, isDel ? "DELETED" : "EDITED"),
          h(RN.Text, { style: styles.muted }, e.authorName + " \u00B7 " + e.channelName)),
        body,
        h(RN.Text, { style: [styles.muted, { marginTop: 6 }] }, new Date(e.at).toLocaleString() + " \u00B7 tap to copy"));
    });

    function LocalEditCard() {
      var chId = openChannelId();
      var DOT = " " + String.fromCharCode(183) + " ";
      var kids = [
        h(RN.Text, { key: "t", style: styles.title }, "Local edit (visual only)"),
        h(RN.Text, { key: "d", style: [styles.desc, { marginBottom: 8 }] }, "Changes how a message looks on this device only. Nobody else sees it and nothing is sent to Discord. Works on any message, yours or anyone else's. Open the channel in chat first, then come back here. Shortcut in chat: /localedit text:... n:1")
      ];
      var selMsg = null;
      if (chId && selectedId) {
        try { selMsg = MessageStore.getMessage(chId, selectedId); } catch (err) { selMsg = null; }
      }

      if (!chId) {
        kids.push(h(RN.Text, { key: "nochan", style: styles.muted }, "No channel is open right now."));
      } else if (selMsg) {
        var le = localEdits[selectedId];
        kids.push(
          h(RN.Text, { key: "who", style: [styles.muted, { marginBottom: 6 }] }, authorOf(selMsg).name + DOT + channelNameOf(chId)),
          h(RN.TextInput, { key: "in", style: [styles.input, { minHeight: 90, textAlignVertical: "top" }], value: draft, onChangeText: setDraft, multiline: true, autoCapitalize: "sentences", placeholder: "New text", placeholderTextColor: SC.TEXT_MUTED }),
          h(RN.View, { key: "btns", style: styles.btnRow },
            Btn("Apply", function () {
              var res = applyLocalEdit(chId, selectedId, draft);
              toast(res.ok ? "Edited on this device only" : res.reason);
              if (res.ok) { setSelected(null); setTick(tick + 1); }
            }, true),
            le ? Btn("Revert", function () { revertLocalEdit(selectedId); toast("Reverted"); setSelected(null); setTick(tick + 1); }) : null,
            Btn("Back", function () { setSelected(null); })));
      } else {
        var recent = recentMessages(chId, 12);
        kids.push(h(RN.View, { key: "hd", style: [styles.row, { paddingVertical: 4 }] },
          h(RN.Text, { style: styles.muted }, channelNameOf(chId) + DOT + "newest first"),
          h(RN.TouchableOpacity, { style: styles.btn, onPress: function () { setTick(tick + 1); } }, h(RN.Text, { style: styles.btnText }, "Refresh"))));
        if (!recent.length) kids.push(h(RN.Text, { key: "none", style: styles.muted }, "No loaded messages found in this channel."));
        recent.forEach(function (msg) {
          var edited = Boolean(localEdits[msg.id]);
          kids.push(h(RN.TouchableOpacity, {
            key: "m" + msg.id,
            style: [styles.btn, { marginRight: 0, flexDirection: "column", alignItems: "flex-start" }],
            onPress: function () { setSelected(msg.id); setDraft(currentText(msg)); }
          },
            h(RN.Text, { style: [styles.muted, edited ? { color: "#faa61a" } : null] }, authorOf(msg).name + (edited ? DOT + "edited locally" : "")),
            h(RN.Text, { style: styles.text }, clip(currentText(msg) || "(no text)", 90))));
        });
      }

      var count = Object.keys(localEdits).length;
      if (count) {
        kids.push(h(RN.View, { key: "all", style: [styles.row, { marginTop: 6 }] },
          h(RN.Text, { style: styles.muted }, count + " local edit" + (count === 1 ? "" : "s") + " active"),
          h(RN.TouchableOpacity, {
            style: styles.btn,
            onPress: function () {
              V.ui.alerts.showConfirmationAlert({
                title: "Revert all local edits?",
                content: "Every message goes back to its real text on this device.",
                confirmText: "Revert all",
                confirmColor: "red",
                cancelText: "Cancel",
                onConfirm: function () {
                  Object.keys(localEdits).forEach(revertLocalEdit);
                  setSelected(null);
                  setTick(tick + 1);
                  toast("All local edits reverted");
                }
              });
            }
          }, h(RN.Text, { style: styles.btnText }, "Revert all"))));
      }
      return h(RN.View, { key: "local", style: styles.card }, kids);
    }

    var children = [
      LocalEditCard(),
      h(RN.View, { key: "opts", style: styles.card },
        h(RN.Text, { style: styles.title }, "Options"),
        Toggle("logDeleted", "Log deleted messages", "Record messages that get deleted while Discord is open."),
        Toggle("keepDeletedVisible", "Keep deleted messages visible", "Cancel the delete in chat and show the message with a deleted marker."),
        Toggle("logEdited", "Log edits", "Record the text before and after each edit."),
        Toggle("showEditedInline", "Show previous text under edited messages", "Appends a quoted 'before' block to the message in chat."),
        Toggle("longPressEdit", "Long-press: Edit message (local)", "Adds an edit entry to the message menu for other people's messages. Visual only, on this device."),
        Toggle("ignoreOwn", "Ignore my own messages"),
        Toggle("ignoreBots", "Ignore bot messages"),
        Toggle("debug", "Debug: record event shapes", "Shows the field names of the last events below. No message text is stored there.")),
      h(RN.View, { key: "style", style: styles.card },
        h(RN.Text, { style: styles.title }, "Deleted message style"),
        h(RN.Text, { style: [styles.desc, { marginBottom: 8 }] }, "Red text: the message keeps its normal formatting and is simply shown in red. The other styles use a code block. Applies to messages deleted after you change it."),
        h(RN.View, { style: styles.btnRow },
          Btn("Red text", function () { storage.settings.deletedStyle = "red"; }, s.deletedStyle === "red"),
          Btn("Red (diff)", function () { storage.settings.deletedStyle = "diff"; }, s.deletedStyle === "diff"),
          Btn("Red (ansi)", function () { storage.settings.deletedStyle = "ansi"; }, s.deletedStyle === "ansi"),
          Btn("Tag only", function () { storage.settings.deletedStyle = "tag"; }, s.deletedStyle === "tag"))),
      h(RN.View, { key: "cap", style: styles.card },
        h(RN.Text, { style: styles.title }, "Log size (kept on disk): " + (Number(s.maxEntries) || DEFAULTS.maxEntries)),
        h(RN.View, { style: styles.btnRow },
          [100, 250, 500, 1000, 2000].map(function (n) {
            return Btn(String(n), function () { storage.settings.maxEntries = n; trimEntries(); persistNow(); }, Number(s.maxEntries) === n);
          }))),
      h(RN.View, { key: "log", style: styles.card },
        h(RN.Text, { style: styles.title }, "Log (" + visible.length + " of " + entries.length + ")"),
        h(RN.TextInput, { style: styles.input, value: query, onChangeText: setQuery, placeholder: "Search author, channel, text", placeholderTextColor: SC.TEXT_MUTED, autoCapitalize: "none", autoCorrect: false }),
        h(RN.View, { style: styles.btnRow },
          Btn("All", function () { setFilter("all"); }, filter === "all"),
          Btn("Deleted", function () { setFilter("deleted"); }, filter === "deleted"),
          Btn("Edited", function () { setFilter("edited"); }, filter === "edited"),
          Btn("Copy shown", function () {
            try { V.metro.common.clipboard.setString(visible.slice(0, limit).map(formatEntry).join("\n\n")); toast("Copied " + Math.min(visible.length, limit) + " entries"); } catch (err) {}
          }),
          Btn("Clear log", function () {
            V.ui.alerts.showConfirmationAlert({
              title: "Clear message log?",
              content: "This removes all " + entries.length + " logged entries from this device.",
              confirmText: "Clear",
              confirmColor: "red",
              cancelText: "Cancel",
              onConfirm: function () { entries = []; persistNow(); toast("Log cleared"); }
            });
          }))),
      cards.length ? cards : h(RN.Text, { key: "empty", style: [styles.muted, { textAlign: "center", marginTop: 12 }] }, "Nothing logged yet."),
      visible.length > limit ? h(RN.View, { key: "more", style: styles.btnRow }, Btn("Show 40 more", function () { setLimit(limit + 40); })) : null
    ];

    var rtAlways = storage.redTypes && typeof storage.redTypes.length === "number" ? JSON.parse(JSON.stringify(storage.redTypes)) : [];
    if (!s.debug) {
      children.push(h(RN.View, { key: "redt0", style: styles.card },
        h(RN.Text, { style: styles.title }, "Red text status"),
        h(RN.Text, { style: styles.muted, selectable: true }, (rtAlways.length ? "Colored:\n" + rtAlways.join("\n") : "No red element drawn yet.") + "\nCounters: elements seen " + redStats.calls + ", direct " + redStats.direct + ", wrapper " + redStats.wrapper + ", marker elsewhere " + redStats.other + ", marker in a string " + redStats.anyMark + ", joiner only " + redStats.joiner + ", label only " + redStats.label)));
    }
    if (s.debug) {
      var evs = storage.lastEvents && typeof storage.lastEvents.length === "number" ? JSON.parse(JSON.stringify(storage.lastEvents)) : [];
      children.push(h(RN.View, { key: "dbg", style: styles.card },
        h(RN.Text, { style: styles.title }, "Last events (field names only)"),
        h(RN.Text, { style: styles.muted, selectable: true }, evs.length ? evs.join("\n") : "No events seen yet. Delete or edit a message from another account.")));
      var rt = storage.redTypes && typeof storage.redTypes.length === "number" ? JSON.parse(JSON.stringify(storage.redTypes)) : [];
      children.push(h(RN.View, { key: "redt", style: styles.card },
        h(RN.Text, { style: styles.title }, "Red text patch"),
        h(RN.Text, { style: styles.muted, selectable: true }, (rt.length ? "Colored element types (how:type{props}):\n" + rt.join("\n") : "No deleted message has been drawn yet, or the red patch did not match anything.") + "\nCounters: elements seen " + redStats.calls + ", direct " + redStats.direct + ", wrapper " + redStats.wrapper + ", marker elsewhere " + redStats.other + ", marker in a string " + redStats.anyMark + ", joiner only " + redStats.joiner + ", label only " + redStats.label)));
      var info = typeof storage.rendererInfo === "string" ? storage.rendererInfo : "";
      children.push(h(RN.View, { key: "insp", style: styles.card },
        h(RN.Text, { style: styles.title }, "Message renderer inspector"),
        h(RN.Text, { style: [styles.desc, { marginBottom: 8 }] }, "Lists export names of Discord's message-rendering modules (no message text). Used to build a true red-text patch."),
        h(RN.View, { style: styles.btnRow },
          Btn("Inspect", function () { storage.rendererInfo = inspectRenderer(); }),
          Btn("Copy result", function () { try { V.metro.common.clipboard.setString(info); toast("Copied"); } catch (err) {} })),
        info ? h(RN.Text, { style: styles.muted, selectable: true }, info) : null));
    }

    return h(RN.ScrollView, { contentContainerStyle: styles.page, keyboardShouldPersistTaps: "handled" }, children);
  }

  return {
    onLoad: function () {
      MessageStore = V.metro.findByStoreName("MessageStore");
      ChannelStore = V.metro.findByStoreName("ChannelStore");
      UserStore = V.metro.findByStoreName("UserStore");
      SelectedChannelStore = V.metro.findByStoreName("SelectedChannelStore");
      FluxDispatcher = V.metro.common.FluxDispatcher;

      if (!MessageStore || typeof MessageStore.getMessage !== "function") throw new Error("MessageStore.getMessage not found");
      if (!FluxDispatcher || !FluxDispatcher._interceptors || typeof FluxDispatcher.dispatch !== "function") throw new Error("FluxDispatcher interceptors not found");
      if (!ChannelStore || !UserStore) throw new Error("ChannelStore/UserStore not found");

      ensureSettings();
      loadSavedLog();
      loadLocalEdits();

      running = true;
      interceptor = createInterceptor();
      FluxDispatcher._interceptors.push(interceptor);
      try {
        registerCommands();
      } catch (e) {
        logger.error(TAG + " could not register commands", e);
      }
      try {
        patchLongPress();
      } catch (e) {
        logger.error(TAG + " could not patch the message action sheet", e);
      }
      try {
        patchRedText();
      } catch (e) {
        logger.error(TAG + " could not install the red text patch", e);
      }
      log("started, " + entries.length + " saved entries, " + Object.keys(localEdits).length + " local edits");
    },

    onUnload: function () {
      running = false;
      try {
        if (FluxDispatcher && FluxDispatcher._interceptors && interceptor) {
          var i = FluxDispatcher._interceptors.indexOf(interceptor);
          if (i !== -1) FluxDispatcher._interceptors.splice(i, 1);
        }
      } catch (e) {}
      interceptor = null;
      sheetUnpatches.forEach(function (u) { try { u(); } catch (e) {} });
      sheetUnpatches = [];
      redUnpatches.forEach(function (u) { try { u(); } catch (e) {} });
      redUnpatches = [];
      timers.forEach(clearTimeout);
      timers = [];
      commandDisposers.forEach(function (d) { try { d(); } catch (e) {} });
      commandDisposers = [];
      persistNow();
      localEdits = {};
      rawCache.clear();
      clean.clear();
      history.clear();
      deletedIds.clear();
    },

    settings: SettingsPage
  };
})();
  })(sub("ml:"));

  var SUITE = (function (vendetta) {
    return(function () {
  "use strict";

  /* Suite for Revenge (Vendetta-compatible plugin format).
     Loaded by Revenge as: vendetta => { return <this file> }
     so this file must stay ONE expression and must not start with a line comment. */

  var V = vendetta;
  var VERSION = "1.0.0";
  var TAG = "[Suite]";
  var ACCENT = "#5865f2";
  var DEFAULT_APP_ID = "1054951789318909972";
  var VIEW_CHANNEL_BIT = 10;
  var RPC_SOCKET = "SuiteRPC";

  var DEFAULTS = {
    showHidden: false,
    quickBar: false,
    fakePing: { everyone: false, skipManaged: true },
    ghostType: false,
    infiniteOn: false,
    typingChannels: [],
    scheduled: [],
    mentions: [],
    mentionLog: { enabled: true, everyone: true, roles: true, max: 300 },
    rolePills: true,
    autoReactEnabled: true,
    rules: [],
    spamMaxCount: 30,
    spamMinDelay: 1.2,
    purgeMax: 100,
    translateTarget: "en",
    degrees: true,
    profiles: [],
    accounts: [],
    reapply: true
  };
  var DEFAULT_ACTIVITY = {
    enabled: false,
    type: 0,
    name: "",
    details: "",
    state: "",
    url: "",
    appId: "",
    largeImage: "",
    largeText: "",
    smallImage: "",
    smallText: "",
    btn1Label: "",
    btn1Url: "",
    btn2Label: "",
    btn2Url: "",
    timeMode: "none",
    customStart: ""
  };
  var DEFAULT_STATUS = { text: "", emoji: "", expiry: "never" };

  var storage = V.plugin.storage;
  var logger = V.logger;

  var running = false;
  var timers = [];
  var unpatches = [];
  var commandDisposers = [];
  var diag = { rolePill: "not tried", hidden: "off", reactCount: 0, lastReact: "", lastError: "" };

  function log() {
    try {
      var args = [TAG];
      for (var i = 0; i < arguments.length; i++) args.push(arguments[i]);
      logger.log.apply(logger, args);
    } catch (e) {}
  }

  function S() {
    return storage.settings;
  }

  function ensureSettings() {
    if (!storage.settings || typeof storage.settings !== "object") storage.settings = {};
    var s = storage.settings;
    var k;
    for (k in DEFAULTS) {
      if (s[k] === undefined) s[k] = DEFAULTS[k] && typeof DEFAULTS[k] === "object" ? JSON.parse(JSON.stringify(DEFAULTS[k])) : DEFAULTS[k];
    }
    if (!s.activity || typeof s.activity !== "object") s.activity = {};
    for (k in DEFAULT_ACTIVITY) if (s.activity[k] === undefined) s.activity[k] = DEFAULT_ACTIVITY[k];
    if (!s.status || typeof s.status !== "object") s.status = {};
    for (k in DEFAULT_STATUS) if (s.status[k] === undefined) s.status[k] = DEFAULT_STATUS[k];
    if (!Array.isArray(s.rules)) s.rules = [];
    if (!Array.isArray(s.profiles)) s.profiles = [];
    if (!Array.isArray(s.accounts)) s.accounts = [];
    if (s.quickBarV !== 2) { s.quickBar = false; s.quickBarV = 2; }
    if (!Array.isArray(s.typingChannels)) s.typingChannels = [];
    if (!Array.isArray(s.scheduled)) s.scheduled = [];
    if (!Array.isArray(s.mentions)) s.mentions = [];
    for (k in DEFAULTS.mentionLog) if (!s.mentionLog || typeof s.mentionLog !== "object") { s.mentionLog = JSON.parse(JSON.stringify(DEFAULTS.mentionLog)); break; } else if (s.mentionLog[k] === undefined) s.mentionLog[k] = DEFAULTS.mentionLog[k];
  }

  function toast(msg) {
    try { V.ui.toasts.showToast(String(msg)); } catch (e) {}
  }

  function clip(str, n) {
    str = String(str == null ? "" : str);
    return str.length > n ? str.slice(0, n - 1) + "..." : str;
  }

  function sleep(ms) {
    return new Promise(function (resolve) {
      var t = setTimeout(resolve, ms);
      timers.push(t);
    });
  }

  function rand(a, b) {
    return a + Math.random() * (b - a);
  }

  function uid() {
    return Date.now().toString(36) + Math.floor(Math.random() * 1679616).toString(36);
  }

  function num(v, fallback) {
    var n = typeof v === "number" ? v : parseFloat(String(v).replace(",", "."));
    return isFinite(n) ? n : fallback;
  }

  function copy(text) {
    try { V.metro.common.clipboard.setString(String(text)); toast("Copied"); } catch (e) { toast("Could not copy"); }
  }

  function store(name) {
    try { return V.metro.findByStoreName(name) || null; } catch (e) { return null; }
  }

  function props() {
    try { return V.metro.findByProps.apply(null, arguments) || null; } catch (e) { return null; }
  }

  var cache = {};
  function lazy(key, fn) {
    if (cache[key] === undefined) {
      var v = null;
      try { v = fn() || null; } catch (e) { v = null; }
      if (v) cache[key] = v;
      else return null;
    }
    return cache[key];
  }

  function stores() {
    return {
      user: lazy("UserStore", function () { return store("UserStore"); }),
      guild: lazy("GuildStore", function () { return store("GuildStore"); }),
      channel: lazy("ChannelStore", function () { return store("ChannelStore"); }),
      member: lazy("GuildMemberStore", function () { return store("GuildMemberStore"); }),
      role: lazy("GuildRoleStore", function () { return store("GuildRoleStore"); }),
      selected: lazy("SelectedChannelStore", function () { return store("SelectedChannelStore"); }),
      selectedGuild: lazy("SelectedGuildStore", function () { return store("SelectedGuildStore"); })
    };
  }

  function restApi() {
    return lazy("rest", function () { return props("getAPIBaseURL", "get"); });
  }

  function msgActions() {
    return lazy("msg", function () { return props("sendBotMessage", "sendMessage") || props("sendMessage", "receiveMessage"); });
  }

  function dispatcher() {
    return V.metro.common.FluxDispatcher;
  }

  function meId() {
    try {
      var u = stores().user;
      var me = u && u.getCurrentUser && u.getCurrentUser();
      return me ? me.id : null;
    } catch (e) {
      return null;
    }
  }

  function userName(u) {
    if (!u) return "unknown";
    return u.globalName || u.global_name || u.username || u.id || "unknown";
  }

  /* ---- REST ---- */

  function rest(method, url, body) {
    var R = restApi();
    if (!R) return Promise.reject(new Error("Discord REST module not found"));
    var fn = R[method] || (method === "del" ? R["delete"] : null);
    if (typeof fn !== "function") return Promise.reject(new Error("REST method missing: " + method));
    var opts = { url: url };
    if (body !== undefined) opts.body = body;
    return fn.call(R, opts);
  }

  function retryAfterMs(err) {
    try {
      var b = err && (err.body || (err.response && err.response.body));
      var s = b && (b.retry_after != null ? b.retry_after : (b.body && b.body.retry_after));
      if (typeof s === "number") return Math.ceil(s * 1000) + 250;
    } catch (e) {}
    return 0;
  }

  function restRetry(method, url, body, tries) {
    tries = tries == null ? 3 : tries;
    return rest(method, url, body).catch(function (err) {
      var wait = retryAfterMs(err);
      if (wait > 0 && tries > 0 && running) {
        return sleep(Math.min(wait, 20000)).then(function () { return restRetry(method, url, body, tries - 1); });
      }
      throw err;
    });
  }

  function errText(err) {
    try {
      if (!err) return "unknown error";
      var b = err.body || (err.response && err.response.body);
      if (b && b.message) return b.message + (err.status ? " (" + err.status + ")" : "");
      if (err.message) return err.message;
      if (err.status) return "HTTP " + err.status;
      return String(err);
    } catch (e) {
      return "error";
    }
  }


  /* ================= calculator (own parser, no eval) ================= */

  function formatNumber(n) {
    if (typeof n !== "number" || isNaN(n)) return "undefined";
    if (!isFinite(n)) return n > 0 ? "infinity" : "-infinity";
    if (n === 0) return "0";
    var a = Math.abs(n);
    if (a >= 1e15 || a < 1e-9) {
      var e = n.toExponential(9);
      var parts = e.split("e");
      var mant = parts[0];
      if (mant.indexOf(".") !== -1) mant = mant.replace(/0+$/, "").replace(/\.$/, "");
      return mant + "e" + parts[1].replace("+", "");
    }
    var s = String(parseFloat(n.toPrecision(12)));
    if (s.indexOf("e") !== -1) return String(Number(n.toPrecision(12)).toFixed(12)).replace(/0+$/, "").replace(/\.$/, "");
    return s;
  }

  function factorial(n) {
    if (n < 0 || n !== Math.floor(n)) throw new Error("factorial needs a whole number");
    if (n > 170) return Infinity;
    var r = 1;
    for (var i = 2; i <= n; i++) r *= i;
    return r;
  }

  function gcd(a, b) {
    a = Math.abs(Math.round(a));
    b = Math.abs(Math.round(b));
    while (b) { var t = b; b = a % b; a = t; }
    return a;
  }

  var CONSTS = { pi: Math.PI, e: Math.E, tau: Math.PI * 2, phi: (1 + Math.sqrt(5)) / 2 };

  function calcFuncs(deg) {
    var toRad = function (x) { return deg ? x * Math.PI / 180 : x; };
    var fromRad = function (x) { return deg ? x * 180 / Math.PI : x; };
    return {
      sqrt: Math.sqrt, cbrt: Math.cbrt, abs: Math.abs, exp: Math.exp, floor: Math.floor, ceil: Math.ceil,
      round: Math.round, sign: Math.sign, trunc: Math.trunc, ln: Math.log, log: Math.log10, log10: Math.log10, log2: Math.log2,
      sin: function (x) { return Math.sin(toRad(x)); },
      cos: function (x) { return Math.cos(toRad(x)); },
      tan: function (x) { return Math.tan(toRad(x)); },
      asin: function (x) { return fromRad(Math.asin(x)); },
      acos: function (x) { return fromRad(Math.acos(x)); },
      atan: function (x) { return fromRad(Math.atan(x)); },
      sinh: Math.sinh, cosh: Math.cosh, tanh: Math.tanh,
      min: Math.min, max: Math.max, pow: Math.pow, hypot: Math.hypot,
      fact: factorial, gcd: gcd,
      lcm: function (a, b) { return Math.abs(a * b) / (gcd(a, b) || 1); },
      rad: function (x) { return x * Math.PI / 180; },
      deg: function (x) { return x * 180 / Math.PI; },
      mod: function (a, b) { return a % b; }
    };
  }

  function tokenize(src) {
    var toks = [];
    var i = 0;
    var m;
    while (i < src.length) {
      var c = src.charAt(i);
      if (c === " " || c === "\t" || c === "\n") { i++; continue; }
      if ((c >= "0" && c <= "9") || (c === "." && src.charAt(i + 1) >= "0" && src.charAt(i + 1) <= "9")) {
        m = /^(?:\d+\.?\d*|\.\d+)(?:e[+-]?\d+)?/.exec(src.slice(i));
        toks.push({ t: "num", v: parseFloat(m[0]) });
        i += m[0].length;
        continue;
      }
      if ((c >= "a" && c <= "z") || c === "_") {
        m = /^[a-z_][a-z_0-9]*/.exec(src.slice(i));
        toks.push({ t: "id", v: m[0] });
        i += m[0].length;
        continue;
      }
      if (c === "*" && src.charAt(i + 1) === "*") { toks.push({ t: "op", v: "^" }); i += 2; continue; }
      if ("+-*/^%!(),".indexOf(c) !== -1) { toks.push({ t: "op", v: c }); i++; continue; }
      throw new Error("Unexpected '" + c + "'");
    }
    return toks;
  }

  function calcEval(input, deg) {
    var src = String(input).toLowerCase().replace(/(\d+(?:\.\d+)?)\s*%\s*of\s+/g, "($1/100)*");
    src = src.replace(/\bx\b/g, "*");
    if (!src.trim()) throw new Error("Empty expression");
    if (src.length > 400) throw new Error("Expression too long");
    var toks = tokenize(src);
    var pos = 0;
    var funcs = calcFuncs(deg !== false);
    var depth = 0;

    function peek(o) { return toks[pos + (o || 0)]; }
    function isOp(tok, v) { return tok && tok.t === "op" && tok.v === v; }
    function startsOperand(tok) { return tok && (tok.t === "num" || tok.t === "id" || isOp(tok, "(")); }

    function expr() {
      var v = term();
      while (isOp(peek(), "+") || isOp(peek(), "-")) {
        var op = toks[pos++].v;
        var r = term();
        v = op === "+" ? v + r : v - r;
      }
      return v;
    }

    function term() {
      var v = unary();
      for (;;) {
        var t = peek();
        if (isOp(t, "*") || isOp(t, "/")) {
          pos++;
          var r = unary();
          if (t.v === "/" && r === 0) throw new Error("Cannot divide by zero");
          v = t.v === "*" ? v * r : v / r;
        } else if (isOp(t, "%") && startsOperand(peek(1))) {
          pos++;
          v = v % unary();
        } else if (startsOperand(t)) {
          v = v * unary();
        } else {
          return v;
        }
      }
    }

    function unary() {
      var t = peek();
      if (isOp(t, "-")) { pos++; return -unary(); }
      if (isOp(t, "+")) { pos++; return unary(); }
      return power();
    }

    function power() {
      var base = postfix();
      if (isOp(peek(), "^")) {
        pos++;
        return Math.pow(base, unary());
      }
      return base;
    }

    function postfix() {
      var v = primary();
      for (;;) {
        var t = peek();
        if (isOp(t, "!")) { pos++; v = factorial(v); }
        else if (isOp(t, "%") && !startsOperand(peek(1))) { pos++; v = v / 100; }
        else return v;
      }
    }

    function primary() {
      var t = toks[pos++];
      if (!t) throw new Error("Unexpected end");
      if (t.t === "num") return t.v;
      if (t.t === "id") {
        if (isOp(peek(), "(")) {
          var fn = funcs[t.v];
          if (!fn) throw new Error("Unknown function " + t.v);
          pos++;
          var args = [];
          if (!isOp(peek(), ")")) {
            for (;;) {
              args.push(expr());
              if (isOp(peek(), ",")) { pos++; continue; }
              break;
            }
          }
          if (!isOp(peek(), ")")) throw new Error("Missing )");
          pos++;
          return fn.apply(null, args);
        }
        if (Object.prototype.hasOwnProperty.call(CONSTS, t.v)) return CONSTS[t.v];
        if (Object.prototype.hasOwnProperty.call(funcs, t.v)) {
          var arg = unary();
          return funcs[t.v](arg);
        }
        throw new Error("Unknown name " + t.v);
      }
      if (isOp(t, "(")) {
        if (++depth > 40) throw new Error("Too deeply nested");
        var v = expr();
        if (!isOp(peek(), ")")) throw new Error("Missing )");
        pos++;
        depth--;
        return v;
      }
      throw new Error("Unexpected '" + t.v + "'");
    }

    var result = expr();
    if (pos < toks.length) throw new Error("Unexpected '" + toks[pos].v + "'");
    return result;
  }

  /* ================= unit converter ================= */

  var UNIT_CATS = {
    Length: { base: "m", units: { mm: 0.001, cm: 0.01, m: 1, km: 1000, "in": 0.0254, ft: 0.3048, yd: 0.9144, mi: 1609.344, nmi: 1852 } },
    Mass: { base: "kg", units: { mg: 0.000001, g: 0.001, kg: 1, t: 1000, oz: 0.028349523125, lb: 0.45359237, st: 6.35029318 } },
    Temperature: { base: "C", units: { C: 1, F: 1, K: 1 } },
    Volume: { base: "l", units: { ml: 0.001, l: 1, tsp: 0.00492892159375, tbsp: 0.01478676478125, floz: 0.0295735295625, cup: 0.2365882365, pt: 0.473176473, qt: 0.946352946, gal: 3.785411784 } },
    Speed: { base: "m/s", units: { "m/s": 1, "km/h": 1 / 3.6, mph: 0.44704, kn: 0.514444444, "ft/s": 0.3048 } },
    Area: { base: "m2", units: { mm2: 0.000001, cm2: 0.0001, m2: 1, ha: 10000, km2: 1000000, in2: 0.00064516, ft2: 0.09290304, acre: 4046.8564224, mi2: 2589988.110336 } },
    Time: { base: "s", units: { ms: 0.001, s: 1, min: 60, h: 3600, d: 86400, wk: 604800, yr: 31557600 } },
    Data: { base: "B", units: { B: 1, KB: 1000, MB: 1000000, GB: 1e9, TB: 1e12, KiB: 1024, MiB: 1048576, GiB: 1073741824, TiB: 1099511627776 } },
    Energy: { base: "J", units: { J: 1, kJ: 1000, cal: 4.184, kcal: 4184, Wh: 3600, kWh: 3600000 } },
    Pressure: { base: "Pa", units: { Pa: 1, kPa: 1000, bar: 100000, psi: 6894.757293, atm: 101325 } },
    Angle: { base: "rad", units: { deg: Math.PI / 180, rad: 1, turn: Math.PI * 2 } }
  };

  var UNIT_WORDS = {
    meter: "m", meters: "m", metre: "m", metres: "m", millimeter: "mm", millimeters: "mm", centimeter: "cm", centimeters: "cm", kilometer: "km", kilometers: "km", kilometre: "km", kilometres: "km",
    inch: "in", inches: "in", foot: "ft", feet: "ft", yard: "yd", yards: "yd", mile: "mi", miles: "mi",
    gram: "g", grams: "g", kilogram: "kg", kilograms: "kg", kilo: "kg", kilos: "kg", ton: "t", tonne: "t", tons: "t", ounce: "oz", ounces: "oz", pound: "lb", pounds: "lb", lbs: "lb", stone: "st",
    celsius: "C", fahrenheit: "F", kelvin: "K", "c": "C", "f": "F", "k": "K",
    liter: "l", liters: "l", litre: "l", litres: "l", milliliter: "ml", milliliters: "ml", teaspoon: "tsp", tablespoon: "tbsp", cups: "cup", pint: "pt", quart: "qt", gallon: "gal", gallons: "gal",
    kph: "km/h", kmh: "km/h", knot: "kn", knots: "kn", mps: "m/s",
    sec: "s", secs: "s", second: "s", seconds: "s", minute: "min", minutes: "min", mins: "min", hour: "h", hours: "h", hr: "h", hrs: "h", day: "d", days: "d", week: "wk", weeks: "wk", year: "yr", years: "yr",
    byte: "B", bytes: "B", kb: "KB", mb: "MB", gb: "GB", tb: "TB", kib: "KiB", mib: "MiB", gib: "GiB", tib: "TiB",
    joule: "J", joules: "J", calorie: "cal", calories: "cal", kilocalorie: "kcal", kilocalories: "kcal",
    pascal: "Pa", pascals: "Pa", degrees: "deg", degree: "deg", radian: "rad", radians: "rad", hectare: "ha", hectares: "ha", acres: "acre",
    sqm: "m2", sqft: "ft2", sqkm: "km2", sqmi: "mi2"
  };

  var UNIT_INDEX = null;
  function unitIndex() {
    if (UNIT_INDEX) return UNIT_INDEX;
    UNIT_INDEX = {};
    Object.keys(UNIT_CATS).forEach(function (cat) {
      Object.keys(UNIT_CATS[cat].units).forEach(function (u) {
        UNIT_INDEX[u] = { cat: cat, key: u };
        if (!UNIT_INDEX[u.toLowerCase()] || u.toLowerCase() === u) UNIT_INDEX[u.toLowerCase()] = { cat: cat, key: u };
      });
    });
    Object.keys(UNIT_WORDS).forEach(function (w) {
      var key = UNIT_WORDS[w];
      var hit = null;
      Object.keys(UNIT_CATS).forEach(function (cat) { if (UNIT_CATS[cat].units[key] !== undefined) hit = { cat: cat, key: key }; });
      if (hit) UNIT_INDEX[w] = hit;
    });
    return UNIT_INDEX;
  }

  function findUnit(word) {
    var idx = unitIndex();
    var w = String(word).trim();
    if (idx[w]) return idx[w];
    var l = w.toLowerCase();
    if (idx[l]) return idx[l];
    return null;
  }

  var rateCache = { at: 0, rates: null };

  function fetchRates() {
    if (rateCache.rates && Date.now() - rateCache.at < 6 * 3600 * 1000) return Promise.resolve(rateCache.rates);
    return fetch("https://open.er-api.com/v6/latest/USD").then(function (r) { return r.json(); }).then(function (j) {
      if (!j || !j.rates) throw new Error("No rates in response");
      rateCache = { at: Date.now(), rates: j.rates };
      return j.rates;
    });
  }

  function convertUnits(value, fromWord, toWord) {
    var a = findUnit(fromWord);
    var b = findUnit(toWord);
    if (a && b) {
      if (a.cat !== b.cat) return Promise.reject(new Error("Cannot convert " + a.cat.toLowerCase() + " to " + b.cat.toLowerCase()));
      if (a.cat === "Temperature") {
        var c = a.key === "C" ? value : a.key === "F" ? (value - 32) * 5 / 9 : value - 273.15;
        var out = b.key === "C" ? c : b.key === "F" ? c * 9 / 5 + 32 : c + 273.15;
        return Promise.resolve(out);
      }
      var u = UNIT_CATS[a.cat].units;
      return Promise.resolve(value * u[a.key] / u[b.key]);
    }
    var fc = String(fromWord).toUpperCase();
    var tc = String(toWord).toUpperCase();
    if (/^[A-Z]{3}$/.test(fc) && /^[A-Z]{3}$/.test(tc)) {
      return fetchRates().then(function (rates) {
        if (rates[fc] == null) throw new Error("Unknown currency " + fc);
        if (rates[tc] == null) throw new Error("Unknown currency " + tc);
        return value / rates[fc] * rates[tc];
      });
    }
    return Promise.reject(new Error("Unknown unit: " + (a ? toWord : fromWord)));
  }

  function parseConversion(text) {
    var m = /^\s*(-?\d+(?:[.,]\d+)?(?:e[+-]?\d+)?)\s*([a-zA-Z_/0-9]+)\s*(?:to|in|into|as|->|=)\s*([a-zA-Z_/0-9]+)\s*$/i.exec(String(text));
    if (!m) return null;
    return { value: parseFloat(m[1].replace(",", ".")), from: m[2], to: m[3] };
  }

  /* ================= translator ================= */

  var LANGS = [
    ["en", "English"], ["fr", "French"], ["es", "Spanish"], ["de", "German"], ["it", "Italian"], ["pt", "Portuguese"], ["nl", "Dutch"],
    ["ru", "Russian"], ["uk", "Ukrainian"], ["pl", "Polish"], ["tr", "Turkish"], ["ar", "Arabic"], ["he", "Hebrew"], ["hi", "Hindi"],
    ["ja", "Japanese"], ["ko", "Korean"], ["zh-CN", "Chinese (Simplified)"], ["zh-TW", "Chinese (Traditional)"], ["vi", "Vietnamese"],
    ["th", "Thai"], ["id", "Indonesian"], ["sv", "Swedish"], ["no", "Norwegian"], ["da", "Danish"], ["fi", "Finnish"], ["el", "Greek"],
    ["cs", "Czech"], ["ro", "Romanian"], ["hu", "Hungarian"], ["la", "Latin"], ["ca", "Catalan"], ["fa", "Persian"], ["bn", "Bengali"]
  ];

  function langCode(input) {
    var q = String(input || "").trim().toLowerCase();
    if (!q) return null;
    var i;
    for (i = 0; i < LANGS.length; i++) if (LANGS[i][0].toLowerCase() === q) return LANGS[i][0];
    for (i = 0; i < LANGS.length; i++) if (LANGS[i][1].toLowerCase() === q) return LANGS[i][0];
    for (i = 0; i < LANGS.length; i++) if (LANGS[i][1].toLowerCase().indexOf(q) === 0) return LANGS[i][0];
    return null;
  }

  function langName(code) {
    for (var i = 0; i < LANGS.length; i++) if (LANGS[i][0] === code) return LANGS[i][1];
    return code;
  }

  function translateText(text, target, source) {
    var tl = langCode(target) || target || "en";
    var url = "https://translate.googleapis.com/translate_a/single?client=gtx&sl=" + encodeURIComponent(source || "auto") +
      "&tl=" + encodeURIComponent(tl) + "&dt=t&q=" + encodeURIComponent(text);
    return fetch(url).then(function (r) {
      if (!r.ok) throw new Error("Translate service answered " + r.status);
      return r.json();
    }).then(function (j) {
      if (!j || !j[0]) throw new Error("No translation returned");
      var out = "";
      for (var i = 0; i < j[0].length; i++) if (j[0][i] && typeof j[0][i][0] === "string") out += j[0][i][0];
      return { text: out, from: typeof j[2] === "string" ? j[2] : "auto", to: tl };
    });
  }


  /* ================= permissions ================= */

  var PERM_NAMES = {
    0: "Create invite", 1: "Kick members", 2: "Ban members", 3: "Administrator", 4: "Manage channels", 5: "Manage server", 6: "Add reactions",
    7: "View audit log", 8: "Priority speaker", 9: "Video / stream", 10: "View channel", 11: "Send messages", 12: "Send TTS messages",
    13: "Manage messages", 14: "Embed links", 15: "Attach files", 16: "Read message history", 17: "Mention everyone", 18: "Use external emoji",
    19: "View server insights", 20: "Connect", 21: "Speak", 22: "Mute members", 23: "Deafen members", 24: "Move members", 25: "Use voice activity",
    26: "Change nickname", 27: "Manage nicknames", 28: "Manage roles", 29: "Manage webhooks", 30: "Manage expressions", 31: "Use app commands",
    32: "Request to speak", 33: "Manage events", 34: "Manage threads", 35: "Create public threads", 36: "Create private threads", 37: "Use external stickers",
    38: "Send in threads", 39: "Use activities", 40: "Timeout members", 41: "View monetization insights", 42: "Use soundboard", 43: "Create expressions",
    44: "Create events", 45: "Use external sounds", 46: "Send voice messages", 49: "Send polls", 50: "Use external apps"
  };
  var PERM_BITS = 51;

  /* permission value (BigInt, number or decimal string) -> array of booleans */
  function toBits(v) {
    var bits = [];
    var i;
    for (i = 0; i < 64; i++) bits.push(false);
    if (v == null || v === "") return bits;
    var s = String(v).replace(/n$/, "");
    if (!/^\d+$/.test(s)) return bits;
    var digits = [];
    for (i = 0; i < s.length; i++) digits.push(s.charCodeAt(i) - 48);
    var idx = 0;
    while (digits.length && idx < 64) {
      var rem = 0;
      var next = [];
      for (i = 0; i < digits.length; i++) {
        var cur = rem * 10 + digits[i];
        var q = Math.floor(cur / 2);
        rem = cur % 2;
        if (next.length || q) next.push(q);
      }
      bits[idx++] = rem === 1;
      digits = next;
    }
    return bits;
  }

  function bitsOr(a, b) {
    return a.map(function (x, i) { return x || b[i]; });
  }

  function bitsAndNot(a, b) {
    return a.map(function (x, i) { return x && !b[i]; });
  }

  function allBits() {
    var r = [];
    for (var i = 0; i < 64; i++) r.push(true);
    return r;
  }

  function permList(bits) {
    var out = [];
    for (var i = 0; i < PERM_BITS; i++) if (bits[i] && PERM_NAMES[i]) out.push(PERM_NAMES[i]);
    return out;
  }

  /* ================= server data ================= */

  var CH_TYPES = { 0: "Text", 1: "DM", 2: "Voice", 3: "Group DM", 4: "Category", 5: "Announcement", 10: "Thread", 11: "Thread", 12: "Thread", 13: "Stage", 14: "Directory", 15: "Forum", 16: "Media" };
  var CH_MARK = { 0: "#", 2: "))", 4: ">", 5: "!", 13: "((", 15: "[]", 16: "[]" };

  function objValues(o) {
    if (!o) return [];
    if (Array.isArray(o)) return o.slice();
    if (typeof o.values === "function" && !(o.constructor === Object)) {
      try { return Array.from(o.values()); } catch (e) {}
    }
    return Object.keys(o).map(function (k) { return o[k]; });
  }

  function guildList() {
    var st = stores();
    if (!st.guild || typeof st.guild.getGuilds !== "function") return [];
    var list = objValues(st.guild.getGuilds());
    list.sort(function (a, b) { return String(a.name).toLowerCase() < String(b.name).toLowerCase() ? -1 : 1; });
    return list;
  }

  function guildById(id) {
    var st = stores();
    try { return st.guild.getGuild(id); } catch (e) { return null; }
  }

  function guildIconUrl(g) {
    return g && g.icon ? "https://cdn.discordapp.com/icons/" + g.id + "/" + g.icon + ".png?size=64" : null;
  }

  function userAvatarUrl(u) {
    if (!u || !u.id) return null;
    if (u.avatar) return "https://cdn.discordapp.com/avatars/" + u.id + "/" + u.avatar + ".png?size=64";
    return null;
  }

  function rolesOf(gid) {
    var st = stores();
    var raw = null;
    try { if (st.role && typeof st.role.getRoles === "function") raw = st.role.getRoles(gid); } catch (e) {}
    if (!raw) {
      var g = guildById(gid);
      raw = g && g.roles;
    }
    var list = objValues(raw);
    list.sort(function (a, b) { return (b.position || 0) - (a.position || 0); });
    return list;
  }

  function roleById(gid, rid) {
    var list = rolesOf(gid);
    for (var i = 0; i < list.length; i++) if (list[i].id === rid) return list[i];
    return null;
  }

  function roleColor(role) {
    var c = role && (role.colorString || role.color);
    if (typeof c === "string" && c) return c;
    if (typeof c === "number" && c > 0) return "#" + ("000000" + c.toString(16)).slice(-6);
    return null;
  }

  function channelsOf(gid) {
    var st = stores();
    var raw = null;
    try { if (st.channel && typeof st.channel.getMutableGuildChannelsForGuild === "function") raw = st.channel.getMutableGuildChannelsForGuild(gid); } catch (e) {}
    var list = objValues(raw).filter(function (c) { return c && c.type !== 10 && c.type !== 11 && c.type !== 12; });
    return list;
  }

  /* asks Discord's server for the full channel list of a guild (names are not hidden by permissions) */
  function fetchRemoteChannels(gid) {
    return rest("get", "/guilds/" + gid + "/channels").then(function (res) {
      var b = res && res.body;
      if (!Array.isArray(b)) throw new Error("Unexpected answer from Discord");
      return b.filter(function (c) { return c && c.type !== 10 && c.type !== 11 && c.type !== 12; });
    });
  }

  function parentOf(ch) {
    return ch.parent_id || ch.parentId || null;
  }

  /* categories first (by position), each followed by its channels */
  function orderedChannels(gid, list) {
    var all = list || channelsOf(gid);
    var byPos = function (a, b) {
      var ta = a.type === 2 || a.type === 13 ? 1 : 0;
      var tb = b.type === 2 || b.type === 13 ? 1 : 0;
      if (ta !== tb) return ta - tb;
      return (a.position || 0) - (b.position || 0);
    };
    var cats = all.filter(function (c) { return c.type === 4; }).sort(function (a, b) { return (a.position || 0) - (b.position || 0); });
    var out = [];
    var loose = all.filter(function (c) { return c.type !== 4 && !parentOf(c); }).sort(byPos);
    loose.forEach(function (c) { out.push({ ch: c, indent: 0 }); });
    cats.forEach(function (cat) {
      out.push({ ch: cat, indent: 0 });
      all.filter(function (c) { return c.type !== 4 && parentOf(c) === cat.id; }).sort(byPos).forEach(function (c) { out.push({ ch: c, indent: 1 }); });
    });
    var known = {};
    out.forEach(function (o) { known[o.ch.id] = true; });
    all.filter(function (c) { return !known[c.id]; }).sort(byPos).forEach(function (c) { out.push({ ch: c, indent: 0 }); });
    return out;
  }

  function overwritesOf(ch) {
    var raw = ch && (ch.permissionOverwrites || ch.permission_overwrites);
    var list = objValues(raw);
    return list.map(function (o) {
      var t = o.type;
      var isRole = t === 0 || t === "role" || t === "0";
      return { id: o.id, isRole: isRole, allow: toBits(o.allow), deny: toBits(o.deny) };
    });
  }

  function myRoleIds(gid, uid) {
    var st = stores();
    try {
      var m = st.member && st.member.getMember(gid, uid);
      return (m && m.roles) || [];
    } catch (e) {
      return [];
    }
  }

  /* effective permissions of one user in one channel, using the standard Discord algorithm */
  function effectivePerms(gid, ch, uid) {
    var g = guildById(gid);
    if (!g || !uid) return null;
    if (g.ownerId === uid || g.owner_id === uid) return allBits();
    var roles = rolesOf(gid);
    var byId = {};
    roles.forEach(function (r) { byId[r.id] = r; });
    var mine = myRoleIds(gid, uid);
    var base = toBits(byId[gid] ? byId[gid].permissions : 0);
    mine.forEach(function (rid) { if (byId[rid]) base = bitsOr(base, toBits(byId[rid].permissions)); });
    if (base[3]) return allBits();
    if (!ch) return base;
    var perms = base;
    var ows = overwritesOf(ch);
    var i;
    for (i = 0; i < ows.length; i++) {
      if (ows[i].isRole && ows[i].id === gid) { perms = bitsOr(bitsAndNot(perms, ows[i].deny), ows[i].allow); }
    }
    var deny = toBits(0);
    var allow = toBits(0);
    for (i = 0; i < ows.length; i++) {
      if (ows[i].isRole && ows[i].id !== gid && mine.indexOf(ows[i].id) !== -1) {
        deny = bitsOr(deny, ows[i].deny);
        allow = bitsOr(allow, ows[i].allow);
      }
    }
    perms = bitsOr(bitsAndNot(perms, deny), allow);
    for (i = 0; i < ows.length; i++) {
      if (!ows[i].isRole && ows[i].id === uid) perms = bitsOr(bitsAndNot(perms, ows[i].deny), ows[i].allow);
    }
    return perms;
  }

  function canView(gid, ch) {
    var uid = meId();
    var p = effectivePerms(gid, ch, uid);
    if (!p) return true;
    if (ch && ch.type === 4) {
      return p[VIEW_CHANNEL_BIT];
    }
    return p[VIEW_CHANNEL_BIT];
  }

  function targetName(gid, ow) {
    if (ow.isRole) {
      if (ow.id === gid) return "@everyone";
      var r = roleById(gid, ow.id);
      return r ? "@" + r.name : "role " + ow.id;
    }
    var st = stores();
    var u = null;
    try { u = st.user && st.user.getUser(ow.id); } catch (e) {}
    return u ? userName(u) : "user " + ow.id;
  }

  /* ---- role members ---- */

  function cachedMembers(gid) {
    var st = stores();
    var out = [];
    if (!st.member) return out;
    try {
      if (typeof st.member.getMembers === "function") {
        out = objValues(st.member.getMembers(gid));
      } else if (typeof st.member.getMemberIds === "function") {
        out = st.member.getMemberIds(gid).map(function (id) { return st.member.getMember(gid, id); }).filter(Boolean);
      }
    } catch (e) {}
    return out;
  }

  function memberUserId(m) {
    return m && (m.userId || m.user_id || (m.user && m.user.id) || m.id);
  }

  function membersWithRole(gid, rid) {
    var ids = [];
    if (rid === gid) return { ids: ids, everyone: true };
    cachedMembers(gid).forEach(function (m) {
      if (m && Array.isArray(m.roles) && m.roles.indexOf(rid) !== -1) ids.push(memberUserId(m));
    });
    return { ids: ids, everyone: false };
  }

  function loadRoleMemberIds(gid, rid) {
    return rest("get", "/guilds/" + gid + "/roles/" + rid + "/member-ids").then(function (res) {
      var b = res && res.body;
      return Array.isArray(b) ? b.map(String) : [];
    });
  }

  function askGatewayForMembers(gid, userIds) {
    try {
      dispatcher().dispatch({ type: "GUILD_MEMBERS_REQUEST", guildIds: [gid], userIds: userIds, limit: 100 });
      return true;
    } catch (e) {
      return false;
    }
  }

  function userLabel(id) {
    var st = stores();
    var u = null;
    try { u = st.user && st.user.getUser(id); } catch (e) {}
    return { id: id, name: u ? userName(u) : "user " + id, avatar: userAvatarUrl(u), known: Boolean(u) };
  }


  /* ================= messages: send, spam, purge ================= */

  function sendPublic(channelId, content) {
    var MA = msgActions();
    if (!MA || typeof MA.sendMessage !== "function") return Promise.reject(new Error("Message sender not found"));
    var nonce = String((Date.now() - 1420070400000) * 4194304);
    return Promise.resolve(MA.sendMessage(channelId, { content: content, tts: false, invalidEmojis: [], validNonShortcutEmojis: [], nonce: nonce }, undefined, { nonce: nonce }));
  }

  /* shows text only to you: a local bot message, or a plain alert when that is not available */
  function sendLocal(channelId, content, title) {
    var MA = msgActions();
    if (channelId && MA && typeof MA.sendBotMessage === "function") {
      try { MA.sendBotMessage(channelId, content); return; } catch (e) {}
    }
    try {
      var RN = V.metro.common.ReactNative;
      RN.Alert.alert(title || "Result", content);
    } catch (e2) {
      toast(content);
    }
  }

  var spamJob = null;

  function stopSpam() {
    if (spamJob) spamJob.cancel = true;
    return Boolean(spamJob);
  }

  function startSpam(channelId, text, count, delaySec) {
    var s = S();
    if (spamJob) return Promise.reject(new Error("A spam run is already going, use /stopspam"));
    if (!channelId) return Promise.reject(new Error("No channel selected"));
    text = String(text || "");
    if (!text.trim()) return Promise.reject(new Error("Text is empty"));
    if (text.length > 2000) return Promise.reject(new Error("Text is longer than 2000 characters"));
    count = Math.max(1, Math.min(Math.floor(num(count, 1)), s.spamMaxCount));
    var delay = Math.max(s.spamMinDelay, num(delaySec, s.spamMinDelay));
    var job = { cancel: false, sent: 0, total: count, channelId: channelId };
    spamJob = job;
    return new Promise(function (resolve) {
      function finish(error) {
        spamJob = null;
        resolve({ sent: job.sent, total: count, stopped: job.cancel, error: error || null });
      }
      function step(i) {
        if (!running || job.cancel || i >= count) return finish(null);
        sendPublic(channelId, text).then(function () {
          job.sent++;
          return sleep(delay * 1000 + rand(0, 300));
        }).then(function () { step(i + 1); }).catch(function (err) { finish(errText(err)); });
      }
      step(0);
    });
  }

  function spamState() {
    return spamJob ? { sent: spamJob.sent, total: spamJob.total } : null;
  }

  var purgeJob = null;

  function stopPurge() {
    if (purgeJob) purgeJob.cancel = true;
    return Boolean(purgeJob);
  }

  var DELETABLE_TYPES = { 0: true, 19: true, 20: true, 21: true, 23: true };

  function fetchPage(channelId, before) {
    var url = "/channels/" + channelId + "/messages?limit=100" + (before ? "&before=" + before : "");
    return restRetry("get", url).then(function (res) { return Array.isArray(res && res.body) ? res.body : []; });
  }

  /* finds the newest `count` messages of yours in the channel (optionally containing a word) */
  function collectOwn(channelId, count, contains) {
    var me = meId();
    var found = [];
    var needle = contains ? String(contains).toLowerCase() : "";
    var scanned = 0;
    function page(before, n) {
      if (n >= 15 || found.length >= count) return Promise.resolve();
      return fetchPage(channelId, before).then(function (msgs) {
        scanned += msgs.length;
        for (var i = 0; i < msgs.length && found.length < count; i++) {
          var m = msgs[i];
          if (m.author && m.author.id === me && DELETABLE_TYPES[m.type || 0]) {
            if (!needle || String(m.content || "").toLowerCase().indexOf(needle) !== -1) found.push(m.id);
          }
        }
        if (msgs.length < 100 || found.length >= count) return null;
        return page(msgs[msgs.length - 1].id, n + 1);
      });
    }
    return page(null, 0).then(function () { return { ids: found, scanned: scanned }; });
  }

  function purgeOwn(channelId, count, contains, onProgress) {
    if (purgeJob) return Promise.reject(new Error("A purge is already running"));
    if (!channelId) return Promise.reject(new Error("No channel selected"));
    var max = S().purgeMax;
    count = Math.max(1, Math.min(Math.floor(num(count, 1)), max));
    var job = { cancel: false, deleted: 0, total: 0 };
    purgeJob = job;
    return collectOwn(channelId, count, contains).then(function (res) {
      job.total = res.ids.length;
      var i = 0;
      function next() {
        if (!running || job.cancel || i >= res.ids.length) return Promise.resolve();
        var id = res.ids[i++];
        return restRetry("del", "/channels/" + channelId + "/messages/" + id).then(function () {
          job.deleted++;
          if (onProgress) onProgress(job.deleted, job.total);
        }).catch(function (err) {
          if (err && err.status === 404) return null;
          throw err;
        }).then(function () { return sleep(rand(420, 760)); }).then(next);
      }
      return next().then(function () { return { deleted: job.deleted, found: res.ids.length, scanned: res.scanned, stopped: job.cancel }; });
    }).then(function (r) { purgeJob = null; return r; }, function (err) { purgeJob = null; throw err; });
  }

  /* ================= auto react ================= */

  function parseEmojis(text) {
    var out = [];
    String(text || "").split(/[\s,]+/).forEach(function (t) {
      if (!t) return;
      var m = /^<a?:([A-Za-z0-9_]+):(\d+)>$/.exec(t) || /^([A-Za-z0-9_]+):(\d+)$/.exec(t);
      if (m) out.push({ path: encodeURIComponent(m[1] + ":" + m[2]), label: ":" + m[1] + ":" });
      else out.push({ path: encodeURIComponent(t), label: t });
    });
    return out.slice(0, 6);
  }

  function addReaction(channelId, messageId, emoji) {
    return restRetry("put", "/channels/" + channelId + "/messages/" + messageId + "/reactions/" + emoji.path + "/@me?location=Message&type=0");
  }

  var reactTimes = [];

  function reactCapOk() {
    var now = Date.now();
    reactTimes = reactTimes.filter(function (t) { return now - t < 60000; });
    return reactTimes.length < 20;
  }

  function ruleMatches(rule, authorId, guildId, channelId) {
    if (!rule || rule.enabled === false || rule.userId !== authorId) return false;
    if (rule.scope === "guild") return Boolean(rule.scopeId) && rule.scopeId === guildId;
    if (rule.scope === "channel") return Boolean(rule.scopeId) && rule.scopeId === channelId;
    return true;
  }

  function runRule(rule, channelId, messageId) {
    var emojis = parseEmojis(rule.emojis);
    var i = 0;
    function next() {
      if (!running || i >= emojis.length || !reactCapOk()) return Promise.resolve();
      var e = emojis[i++];
      reactTimes.push(Date.now());
      return addReaction(channelId, messageId, e).then(function () {
        diag.reactCount++;
        diag.lastReact = e.label + " on " + new Date().toLocaleTimeString();
      }).catch(function (err) {
        diag.lastError = errText(err);
      }).then(function () { return sleep(rand(450, 900)); }).then(next);
    }
    return next();
  }

  function onMessageCreate(p) {
    try {
      if (!running || !S().autoReactEnabled) return;
      var m = p && p.message;
      if (!m || !m.id || !m.channel_id || !m.author) return;
      if (p.optimistic || m.state === "SENDING") return;
      var ts = Date.parse(m.timestamp);
      if (isFinite(ts) && Date.now() - ts > 120000) return;
      var rules = S().rules;
      var guildId = p.guildId || m.guild_id || null;
      if (!guildId) {
        var st = stores();
        var ch = st.channel && st.channel.getChannel(m.channel_id);
        guildId = ch ? (ch.guild_id || ch.guildId || null) : null;
      }
      for (var i = 0; i < rules.length; i++) {
        var rule = rules[i];
        if (!ruleMatches(rule, m.author.id, guildId, m.channel_id)) continue;
        if (Math.random() * 100 >= num(rule.chance, 100)) continue;
        (function (r) {
          sleep(rand(num(r.delayMin, 0.8), Math.max(num(r.delayMin, 0.8), num(r.delayMax, 2.5))) * 1000).then(function () {
            return runRule(r, m.channel_id, m.id);
          });
        })(rule);
      }
    } catch (e) {
      diag.lastError = errText(e);
    }
  }

  /* ================= activity (rich presence) and custom status ================= */

  var ACTIVITY_TYPES = [[0, "Playing"], [1, "Streaming"], [2, "Listening to"], [3, "Watching"], [5, "Competing in"]];

  function resolveImage(appId, value) {
    value = String(value || "").trim();
    if (!value) return Promise.resolve(null);
    if (!/^https?:\/\//i.test(value)) return Promise.resolve(value);
    return rest("post", "/applications/" + appId + "/external-assets", { urls: [value] }).then(function (res) {
      var b = res && res.body;
      var path = b && b[0] && b[0].external_asset_path;
      return path ? "mp:" + path : null;
    });
  }

  function buildActivity(a, assets) {
    var act = { name: a.name || "Activity", type: a.type, application_id: a.appId || DEFAULT_APP_ID, flags: 0 };
    if (a.details) act.details = a.details;
    if (a.state) act.state = a.state;
    if (a.type === 1 && a.url) act.url = a.url;
    if (a.timeMode === "elapsed") act.timestamps = { start: Date.now() };
    else if (a.timeMode === "custom" && a.customStart) {
      var st = Date.parse(a.customStart);
      if (isFinite(st)) act.timestamps = { start: st };
    }
    var imgs = {};
    if (assets && assets.large) { imgs.large_image = assets.large; if (a.largeText) imgs.large_text = a.largeText; }
    if (assets && assets.small) { imgs.small_image = assets.small; if (a.smallText) imgs.small_text = a.smallText; }
    if (imgs.large_image || imgs.small_image) act.assets = imgs;
    var labels = [];
    var urls = [];
    if (a.btn1Label && /^https?:\/\//i.test(a.btn1Url)) { labels.push(a.btn1Label); urls.push(a.btn1Url); }
    if (a.btn2Label && /^https?:\/\//i.test(a.btn2Url)) { labels.push(a.btn2Label); urls.push(a.btn2Url); }
    if (labels.length) { act.buttons = labels; act.metadata = { button_urls: urls }; }
    return act;
  }

  function pushActivity(act) {
    dispatcher().dispatch({ type: "LOCAL_ACTIVITY_UPDATE", activity: act, socketId: RPC_SOCKET });
  }

  function applyActivity() {
    var a = S().activity;
    if (!String(a.name || "").trim()) return Promise.reject(new Error("Give the activity a name first"));
    if (a.type === 1 && !/^https?:\/\//i.test(a.url || "")) return Promise.reject(new Error("Streaming needs a stream link"));
    var appId = a.appId || DEFAULT_APP_ID;
    return Promise.all([resolveImage(appId, a.largeImage), resolveImage(appId, a.smallImage)]).then(function (imgs) {
      pushActivity(buildActivity(a, { large: imgs[0], small: imgs[1] }));
      a.enabled = true;
      return true;
    });
  }

  function clearActivity() {
    S().activity.enabled = false;
    pushActivity(null);
  }

  function expiryIso(kind) {
    var now = Date.now();
    if (kind === "30m") return new Date(now + 30 * 60000).toISOString();
    if (kind === "1h") return new Date(now + 3600000).toISOString();
    if (kind === "4h") return new Date(now + 4 * 3600000).toISOString();
    if (kind === "today") {
      var d = new Date();
      d.setHours(23, 59, 59, 999);
      return d.toISOString();
    }
    return null;
  }

  function applyStatus() {
    var st = S().status;
    var text = String(st.text || "").trim();
    var emoji = String(st.emoji || "").trim();
    if (!text && !emoji) return Promise.reject(new Error("Write some text or an emoji first"));
    var cs = { text: text || null, expires_at: expiryIso(st.expiry) };
    var m = /^<a?:([A-Za-z0-9_]+):(\d+)>$/.exec(emoji);
    if (m) { cs.emoji_name = m[1]; cs.emoji_id = m[2]; }
    else if (emoji) { cs.emoji_name = emoji; cs.emoji_id = null; }
    return rest("patch", "/users/@me/settings", { custom_status: cs });
  }

  function clearStatus() {
    return rest("patch", "/users/@me/settings", { custom_status: null });
  }

  /* ================= hidden channels and role pills ================= */

  /* 1024 = VIEW_CHANNEL */
  function isForcedPerm(arg) {
    try { return Boolean(S().showHidden) && String(arg).replace(/n$/, "") === "1024"; } catch (e) { return false; }
  }
  function isViewChannelArg(arg) { return isForcedPerm(arg); }

  function findAllByProps(name) {
    var out = [];
    try {
      var all = V.metro.findByPropsAll ? V.metro.findByPropsAll(name) : null;
      if (all && all.length) out = Array.prototype.slice.call(all);
    } catch (e) {}
    if (!out.length) {
      var one = props(name);
      if (one) out = [one];
    }
    return out.filter(function (m) { return m && typeof m[name] === "function"; });
  }

  function addViewBit(res) {
    try {
      if (typeof res === "bigint") return res | BigInt(1024);
    } catch (e) {}
    return res;
  }

  function patchHidden() {
    var done = [];
    var PS = store("PermissionStore");
    if (PS) {
      ["can", "canBasicChannel", "canWithPartialContext"].forEach(function (name) {
        if (typeof PS[name] !== "function") return;
        try {
          unpatches.push(V.patcher.instead(name, PS, function (args, orig) {
            if (isForcedPerm(args[0])) return true;
            return orig.apply(PS, args);
          }));
          done.push(name);
        } catch (e) {}
      });
    }
    /* the channel list is built from computePermissions, so add VIEW_CHANNEL to its result */
    findAllByProps("computePermissions").forEach(function (mod, i) {
      try {
        unpatches.push(V.patcher.after("computePermissions", mod, function (args, res) {
          if (!S().showHidden) return undefined;
          return addViewBit(res);
        }));
        done.push("computePermissions#" + i);
      } catch (e) {}
    });
    diag.hidden = done.length ? "patched " + done.join(", ") : "nothing could be patched";
  }

  /* rebuilds the channel list of the open server (member update makes Discord recompute permissions) */
  function refreshChannelList() {
    var st = stores();
    var gid = st.selectedGuild && st.selectedGuild.getGuildId ? st.selectedGuild.getGuildId() : null;
    var me = meId();
    if (!gid || !me) throw new Error("Open a server first");
    var m = st.member.getMember(gid, me);
    if (!m) throw new Error("Your member data is not loaded");
    var action = {
      type: "GUILD_MEMBER_UPDATE", guildId: gid, user: st.user.getCurrentUser(), roles: (m.roles || []).slice(), nick: m.nick,
      avatar: m.avatar, premium_since: m.premiumSince, joined_at: m.joinedAt, pending: m.isPending,
      communication_disabled_until: m.communicationDisabledUntil, flags: m.flags
    };
    dispatcher().dispatch(action);
    return gid;
  }

  var openRoleSheet = function () {};

  function roleByName(name, color) {
    var st = stores();
    var order = [];
    var cur = st.selectedGuild && st.selectedGuild.getGuildId ? st.selectedGuild.getGuildId() : null;
    if (cur) order.push(cur);
    guildList().forEach(function (g) { if (g.id !== cur) order.push(g.id); });
    for (var i = 0; i < order.length; i++) {
      var roles = rolesOf(order[i]).filter(function (r) { return r.name === name; });
      if (!roles.length) continue;
      var pick = roles[0];
      if (roles.length > 1 && color != null) {
        var want = typeof color === "number" ? roleColor({ color: color }) : String(color).toLowerCase();
        for (var j = 0; j < roles.length; j++) {
          var c = roleColor(roles[j]);
          if (c && want && String(c).toLowerCase() === want) { pick = roles[j]; break; }
        }
      }
      return { gid: order[i], rid: pick.id };
    }
    return null;
  }

  function patchRolePills() {
    var targets = findAllByProps("RoleLabel");
    var seenProps = false;
    diag.rolePill = targets.length ? "found " + targets.length + " module(s), waiting for a role pill to be drawn" : "RoleLabel module not found";
    targets.forEach(function (mod) {
      try {
        unpatches.push(V.patcher.after("RoleLabel", mod, function (args, res) {
          try {
            if (!S().rolePills || !res) return undefined;
            var p = args[0];
            if (!p || typeof p !== "object") return undefined;
            if (!seenProps) { seenProps = true; diag.rolePill = "drawn, props: " + Object.keys(p).join(", "); }
            var name = p.name || p.label || p.text;
            if (typeof name !== "string" || !name) return undefined;
            var U = getUI();
            return U.h(U.RN.TouchableOpacity, {
              activeOpacity: 0.7,
              onPress: function () {
                var hit = roleByName(name, p.color);
                diag.rolePill = "tapped \"" + name + "\": " + (hit ? "role found" : "no role with that name in your servers");
                if (hit) openRoleSheet(hit.gid, hit.rid); else toast("Role not found in your servers");
              }
            }, res);
          } catch (e) {
            diag.lastError = errText(e);
            return undefined;
          }
        }));
      } catch (e2) {
        diag.rolePill = "could not patch: " + errText(e2);
      }
    });
  }


  /* ================= extras: copy tools, scheduler, typing, mention log, bulk server actions ================= */

  /* ---- copy tools ---- */

  function lastMessage(cid) {
    try {
      var MS = lazy("MessageStore", function () { return store("MessageStore"); });
      if (!MS || !cid) return null;
      var msgs = MS.getMessages(cid);
      var arr = msgs && (typeof msgs.toArray === "function" ? msgs.toArray() : msgs._array);
      return arr && arr.length ? arr[arr.length - 1] : null;
    } catch (e) {
      return null;
    }
  }

  function guildOfChannel(cid) {
    try {
      var ch = stores().channel.getChannel(cid);
      return ch ? (ch.guild_id || ch.guildId || null) : null;
    } catch (e) {
      return null;
    }
  }

  function messageLink(cid, mid) {
    return "https://discord.com/channels/" + (guildOfChannel(cid) || "@me") + "/" + cid + (mid ? "/" + mid : "");
  }

  function snowflakeDate(id) {
    var n = Number(id);
    if (!isFinite(n) || n < 4194304) return null;
    return new Date(Math.floor(n / 4194304) + 1420070400000);
  }

  function dateText(d) {
    return d ? d.toISOString().replace("T", " ").slice(0, 16) + " UTC" : "unknown";
  }

  /* what: text | link | id | author | channel | server | channellink */
  function copyThing(what, cid) {
    var m;
    if (!cid) return { error: "Open a channel first" };
    if (what === "channel") return { text: cid };
    if (what === "server") {
      var g = guildOfChannel(cid);
      return g ? { text: g } : { error: "This chat is not in a server" };
    }
    if (what === "channellink") return { text: messageLink(cid, null) };
    m = lastMessage(cid);
    if (!m) return { error: "No message loaded in this channel" };
    if (what === "text") return m.content ? { text: String(m.content) } : { error: "The last message has no text" };
    if (what === "link") return { text: messageLink(cid, m.id) };
    if (what === "id") return { text: String(m.id) };
    if (what === "author") return m.author ? { text: String(m.author.id) } : { error: "No author" };
    return { error: "Unknown thing: " + what };
  }

  function userInfo(id) {
    id = String(id || "").replace(/[^0-9]/g, "");
    if (id.length < 15) return null;
    var st = stores();
    var u = null;
    try { u = st.user && st.user.getUser(id); } catch (e) {}
    return {
      id: id,
      name: u ? userName(u) : "not loaded on this phone",
      created: snowflakeDate(id),
      avatar: u && u.avatar ? "https://cdn.discordapp.com/avatars/" + id + "/" + u.avatar + ".png?size=1024" : null
    };
  }

  /* ---- ghost typing and infinite typing ---- */

  var allowTyping = false;
  var typingTimer = null;

  function patchTyping() {
    var did = [];
    var T = props("startTyping", "stopTyping");
    if (T && typeof T.startTyping === "function") {
      try {
        unpatches.push(V.patcher.instead("startTyping", T, function (args, orig) {
          if (S().ghostType) return undefined;
          return orig.apply(T, args);
        }));
        did.push("startTyping");
      } catch (e) {}
    }
    var R = restApi();
    if (R && typeof R.post === "function") {
      try {
        unpatches.push(V.patcher.instead("post", R, function (args, orig) {
          var o = args[0];
          var url = o && typeof o.url === "string" ? o.url.split("?")[0] : "";
          if (!allowTyping && S().ghostType && /\/channels\/\d+\/typing$/.test(url)) return Promise.resolve({ status: 204, body: {} });
          return orig.apply(R, args);
        }));
        did.push("rest");
      } catch (e2) {}
    }
    diag.ghost = did.length ? "patched " + did.join(", ") : "nothing to patch";
  }

  function sendTyping(cid) {
    var p;
    allowTyping = true;
    try { p = rest("post", "/channels/" + cid + "/typing"); } finally { allowTyping = false; }
    return p;
  }

  function typingTick() {
    if (!running || !S().infiniteOn) return;
    S().typingChannels.forEach(function (id) {
      sendTyping(id).catch(function (err) { diag.lastError = "typing: " + errText(err); });
    });
  }

  function stopTypingLoop() {
    if (typingTimer) { clearInterval(typingTimer); typingTimer = null; }
  }

  function startTypingLoop() {
    stopTypingLoop();
    if (!S().infiniteOn || !S().typingChannels.length) return;
    typingTick();
    typingTimer = setInterval(typingTick, 8000);
  }

  function setInfinite(on) {
    S().infiniteOn = Boolean(on);
    if (on) startTypingLoop(); else stopTypingLoop();
  }

  function toggleTypingChannel(cid) {
    var list = S().typingChannels;
    var i = list.indexOf(cid);
    if (i !== -1) list.splice(i, 1);
    else {
      if (list.length >= 5) return false;
      list.push(cid);
    }
    if (S().infiniteOn) startTypingLoop();
    return true;
  }

  /* ---- scheduler ---- */

  var schedTimer = null;

  function addScheduled(cid, text, atMs) {
    text = String(text || "");
    if (!cid) throw new Error("No channel selected");
    if (!text.trim()) throw new Error("Message is empty");
    if (text.length > 2000) throw new Error("Message is longer than 2000 characters");
    if (!isFinite(atMs) || atMs < Date.now() + 5000) throw new Error("Pick a time in the future");
    var list = S().scheduled;
    var pending = list.filter(function (x) { return !x.status; }).length;
    if (pending >= 30) throw new Error("Too many pending messages (30 max)");
    var item = { id: uid(), channelId: cid, text: text, at: atMs, status: "" };
    list.push(item);
    return item;
  }

  function cancelScheduled(id) {
    var list = S().scheduled;
    for (var i = 0; i < list.length; i++) if (list[i].id === id) { list.splice(i, 1); return true; }
    return false;
  }

  function checkScheduled() {
    if (!running) return;
    var now = Date.now();
    var list = S().scheduled;
    list.forEach(function (x) {
      if (x.status || x.at > now) return;
      if (now - x.at > 5 * 60000) { x.status = "missed (app was closed)"; return; }
      x.status = "sending";
      sendPublic(x.channelId, x.text).then(function () { x.status = "sent"; }).catch(function (err) { x.status = "failed: " + errText(err); });
    });
    var done = list.filter(function (x) { return x.status && x.status !== "sending"; });
    while (done.length > 20) {
      var old = done.shift();
      list.splice(list.indexOf(old), 1);
    }
  }

  function startScheduler() {
    if (schedTimer) clearInterval(schedTimer);
    S().scheduled.forEach(function (x) { if (x.status === "sending") x.status = "failed: app closed while sending"; });
    schedTimer = setInterval(checkScheduled, 1000);
  }

  function stopScheduler() {
    if (schedTimer) { clearInterval(schedTimer); schedTimer = null; }
  }

  /* "2026-11-28 18:30" or "18:30" (today, or tomorrow if already past) -> ms */
  function parseWhen(text) {
    text = String(text || "").trim();
    var m = /^(\d{1,2}):(\d{2})$/.exec(text);
    if (m) {
      var d = new Date();
      d.setHours(parseInt(m[1], 10), parseInt(m[2], 10), 0, 0);
      if (d.getTime() < Date.now() + 5000) d.setDate(d.getDate() + 1);
      return d.getTime();
    }
    m = /^(\d{4})-(\d{2})-(\d{2})[ T](\d{1,2}):(\d{2})$/.exec(text);
    if (m) return new Date(parseInt(m[1], 10), parseInt(m[2], 10) - 1, parseInt(m[3], 10), parseInt(m[4], 10), parseInt(m[5], 10), 0, 0).getTime();
    return NaN;
  }

  /* ---- mention log ---- */

  function mentionKind(m, gid, me) {
    var mentions = m.mentions || [];
    for (var i = 0; i < mentions.length; i++) {
      var u = mentions[i];
      if ((u && u.id ? u.id : u) === me) return "mention";
    }
    var ml = S().mentionLog;
    if (ml.everyone && m.mention_everyone) return "everyone";
    if (ml.roles && gid && Array.isArray(m.mention_roles) && m.mention_roles.length) {
      var mine = myRoleIds(gid, me);
      for (var j = 0; j < m.mention_roles.length; j++) if (mine.indexOf(m.mention_roles[j]) !== -1) return "role";
    }
    return null;
  }

  function logMention(p) {
    try {
      var ml = S().mentionLog;
      if (!running || !ml.enabled) return;
      var m = p && p.message;
      var me = meId();
      if (!m || !m.id || !m.author || !me || m.author.id === me || p.optimistic) return;
      var gid = p.guildId || m.guild_id || guildOfChannel(m.channel_id);
      var kind = mentionKind(m, gid, me);
      if (!kind) return;
      var list = S().mentions;
      for (var i = 0; i < list.length; i++) if (list[i].id === m.id) return;
      list.unshift({
        id: m.id, channelId: m.channel_id, guildId: gid || "", authorId: m.author.id, author: userName(m.author),
        content: clip(m.content || "", 400), at: Date.now(), kind: kind
      });
      if (list.length > ml.max) list.length = ml.max;
    } catch (e) {
      diag.lastError = "mention log: " + errText(e);
    }
  }

  /* ---- bulk server actions ---- */

  function ackGuild(gid) {
    return restRetry("post", "/guilds/" + gid + "/ack");
  }

  function leaveGuild(gid) {
    return restRetry("del", "/users/@me/guilds/" + gid, { lurking: false });
  }

  function isOwner(gid) {
    var g = guildById(gid);
    var me = meId();
    return Boolean(g && me && (g.ownerId === me || g.owner_id === me));
  }

  /* runs fn over ids one at a time with a pause, reports progress */
  function bulkRun(ids, fn, onProgress) {
    var out = { ok: [], failed: [], skipped: [] };
    var i = 0;
    function next() {
      if (!running || i >= ids.length) return Promise.resolve(out);
      var id = ids[i++];
      return fn(id).then(function () { out.ok.push(id); }).catch(function (err) {
        out.failed.push({ id: id, error: errText(err) });
      }).then(function () {
        if (onProgress) onProgress(out.ok.length + out.failed.length + out.skipped.length, ids.length);
        return sleep(rand(600, 1100));
      }).then(next);
    }
    return next();
  }

  function markGuildsRead(ids, onProgress) {
    return bulkRun(ids, ackGuild, onProgress);
  }

  function leaveGuilds(ids, onProgress) {
    var go = ids.filter(function (id) { return !isOwner(id); });
    return bulkRun(go, leaveGuild, onProgress).then(function (r) {
      ids.forEach(function (id) { if (isOwner(id)) r.skipped.push(id); });
      return r;
    });
  }


  /* ================= fake ping: mentions that render but notify nobody ================= */

  function sendQuiet(channelId, content) {
    var nonce = String((Date.now() - 1420070400000) * 4194304);
    return restRetry("post", "/channels/" + channelId + "/messages", {
      content: content, nonce: nonce, tts: false, flags: 0,
      allowed_mentions: { parse: [], roles: [], users: [], replied_user: false }
    });
  }

  function fakePingChunks(gid, opts) {
    var roles = rolesOf(gid).filter(function (r) { return r.id !== gid && !(opts.skipManaged && r.managed); });
    var chunks = [];
    var cur = opts.everyone ? "@everyone @here" : "";
    roles.forEach(function (r) {
      var m = "<@&" + r.id + ">";
      if (cur.length + m.length + 1 > 1900) { chunks.push(cur); cur = ""; }
      cur += (cur ? " " : "") + m;
    });
    if (cur) chunks.push(cur);
    return { chunks: chunks, count: roles.length };
  }

  var fakeJob = null;

  /* sends the mention messages with allowed_mentions.parse = [] so nobody gets notified */
  function fakePingAll(channelId, onDone) {
    var gid = guildOfChannel(channelId);
    if (!gid) return Promise.reject(new Error("Use this in a server channel"));
    if (fakeJob) return Promise.reject(new Error("A fake ping is already running"));
    var o = S().fakePing;
    var plan = fakePingChunks(gid, o);
    if (!plan.chunks.length) return Promise.reject(new Error("No roles found in this server"));
    if (plan.chunks.length > 5) return Promise.reject(new Error("Too many roles (" + plan.count + "), limit is 5 messages"));
    fakeJob = true;
    var i = 0;
    var sent = 0;
    function next() {
      if (!running || i >= plan.chunks.length) return Promise.resolve();
      return sendQuiet(channelId, plan.chunks[i++]).then(function () { sent++; return sleep(rand(1100, 1700)); }).then(next);
    }
    return next().then(function () { fakeJob = null; return { messages: sent, roles: plan.count }; }, function (e) { fakeJob = null; throw e; });
  }


  /* ================= slash commands ================= */

  function argOf(args, name) {
    if (!args || typeof args.length !== "number") return undefined;
    for (var i = 0; i < args.length; i++) if (args[i] && args[i].name === name) return args[i].value;
    return undefined;
  }

  function isTrue(v) {
    return v === true || v === "true";
  }

  function channelOf(ctx) {
    return ctx && ctx.channel && ctx.channel.id;
  }

  /* result helper: private by default, public when send is set */
  function deliver(ctx, text, send) {
    var cid = channelOf(ctx);
    if (isTrue(send) && cid) {
      sendPublic(cid, text).catch(function (err) { toast("Could not send: " + errText(err)); });
    } else {
      sendLocal(cid, text);
    }
  }

  function registerCommands() {
    var reg = V.commands && V.commands.registerCommand;
    if (typeof reg !== "function") {
      log("commands API not available");
      return;
    }
    function add(def) {
      try { commandDisposers.push(reg(def)); } catch (e) { logger.error(TAG + " could not register /" + def.name, e); }
    }

    add({
      name: "calc",
      description: "Calculate, e.g. 2*(3+4), 15% of 80, sqrt(2), sin(30)",
      options: [
        { name: "expression", description: "What to calculate", type: 3, required: true },
        { name: "send", description: "Post the result in the channel (default: only you see it)", type: 5, required: false }
      ],
      execute: function (args, ctx) {
        var expr = String(argOf(args, "expression") || "");
        try {
          var r = calcEval(expr, S().degrees);
          deliver(ctx, expr.trim() + " = " + formatNumber(r), argOf(args, "send"));
        } catch (e) {
          toast("Calc: " + errText(e));
        }
      }
    });

    add({
      name: "convert",
      description: "Convert units or currencies, e.g. 10 km to mi, 70 F to C, 20 USD to EUR",
      options: [
        { name: "query", description: "Like: 10 km to mi", type: 3, required: true },
        { name: "send", description: "Post the result in the channel (default: only you see it)", type: 5, required: false }
      ],
      execute: function (args, ctx) {
        var q = String(argOf(args, "query") || "");
        var p = parseConversion(q);
        if (!p) { toast("Use the form: 10 km to mi"); return; }
        convertUnits(p.value, p.from, p.to).then(function (v) {
          deliver(ctx, formatNumber(p.value) + " " + p.from + " = " + formatNumber(v) + " " + p.to, argOf(args, "send"));
        }).catch(function (e) { toast("Convert: " + errText(e)); });
      }
    });

    add({
      name: "translate",
      description: "Translate text (the source language is detected)",
      options: [
        { name: "text", description: "What to translate", type: 3, required: true },
        { name: "to", description: "Language name or code (default: your saved target)", type: 3, required: false },
        { name: "send", description: "Post the translation in the channel (default: only you see it)", type: 5, required: false }
      ],
      execute: function (args, ctx) {
        var text = String(argOf(args, "text") || "");
        var to = String(argOf(args, "to") || S().translateTarget || "en");
        var code = langCode(to);
        if (!code) { toast("Unknown language: " + to); return; }
        translateText(text, code).then(function (r) {
          deliver(ctx, r.text, argOf(args, "send"));
        }).catch(function (e) { toast("Translate: " + errText(e)); });
      }
    });

    add({
      name: "spam",
      description: "Send the same message several times, spaced out",
      options: [
        { name: "text", description: "Message to send", type: 3, required: true },
        { name: "count", description: "How many times (max " + S().spamMaxCount + ")", type: 4, required: true },
        { name: "delay", description: "Seconds between messages (min " + S().spamMinDelay + ")", type: 10, required: false }
      ],
      execute: function (args, ctx) {
        var cid = channelOf(ctx);
        startSpam(cid, argOf(args, "text"), argOf(args, "count"), argOf(args, "delay")).then(function (r) {
          if (r.error) toast("Spam stopped after " + r.sent + ": " + r.error);
          else toast((r.stopped ? "Stopped after " : "Sent ") + r.sent + "/" + r.total);
        }).catch(function (e) { toast("Spam: " + errText(e)); });
        toast("Spam started");
      }
    });

    add({
      name: "stopspam",
      description: "Stop a running /spam",
      options: [],
      execute: function () {
        toast(stopSpam() ? "Stopping" : "Nothing is running");
      }
    });

    add({
      name: "purge",
      description: "Delete your own latest messages in this channel",
      options: [
        { name: "count", description: "How many of your messages (max " + S().purgeMax + ")", type: 4, required: true },
        { name: "contains", description: "Only messages containing this text", type: 3, required: false }
      ],
      execute: function (args, ctx) {
        var cid = channelOf(ctx);
        var count = argOf(args, "count");
        var contains = argOf(args, "contains");
        var run = function () {
          toast("Purging...");
          purgeOwn(cid, count, contains).then(function (r) {
            toast("Deleted " + r.deleted + " of " + r.found + " found" + (r.stopped ? " (stopped)" : ""));
          }).catch(function (e) { toast("Purge: " + errText(e)); });
        };
        if (num(count, 1) >= 10 && V.ui && V.ui.alerts && V.ui.alerts.showConfirmationAlert) {
          V.ui.alerts.showConfirmationAlert({
            title: "Delete " + Math.min(num(count, 1), S().purgeMax) + " messages?",
            content: "This deletes your own latest messages in this channel. It cannot be undone.",
            confirmText: "Delete",
            confirmColor: "red",
            onConfirm: run,
            cancelText: "Cancel"
          });
        } else {
          run();
        }
      }
    });

    add({
      name: "schedule",
      description: "Send a message in this channel later",
      options: [
        { name: "text", description: "Message to send", type: 3, required: true },
        { name: "minutes", description: "Send in this many minutes", type: 10, required: true }
      ],
      execute: function (args, ctx) {
        try {
          var mins = num(argOf(args, "minutes"), 0);
          addScheduled(channelOf(ctx), argOf(args, "text"), Date.now() + mins * 60000);
          toast("Scheduled in " + mins + " min");
        } catch (e) {
          toast("Schedule: " + errText(e));
        }
      }
    });

    add({
      name: "copy",
      description: "Copy something from this channel: text, link, id, author, channel, server",
      options: [{ name: "what", description: "text, link, id, author, channel, channellink or server", type: 3, required: true }],
      execute: function (args, ctx) {
        var r = copyThing(String(argOf(args, "what") || "").toLowerCase().trim(), channelOf(ctx));
        if (r.error) toast(r.error); else copy(r.text);
      }
    });

    add({
      name: "ghost",
      description: "Turn ghost typing on or off",
      options: [{ name: "on", description: "true to hide your typing", type: 5, required: true }],
      execute: function (args) {
        S().ghostType = isTrue(argOf(args, "on"));
        toast("Ghost typing " + (S().ghostType ? "on" : "off"));
      }
    });

    add({
      name: "typeforever",
      description: "Show as typing nonstop in this channel (run again to stop)",
      options: [],
      execute: function (args, ctx) {
        var cid = channelOf(ctx);
        if (!cid) return;
        var had = S().typingChannels.indexOf(cid) !== -1;
        if (had) {
          toggleTypingChannel(cid);
          if (!S().typingChannels.length) setInfinite(false);
          toast("Stopped typing here");
        } else {
          if (!toggleTypingChannel(cid)) { toast("Max 5 channels"); return; }
          setInfinite(true);
          toast("Typing nonstop here");
        }
      }
    });

    add({
      name: "channels",
      description: "List every channel name of this server (even hidden ones), only you see it",
      options: [],
      execute: function (args, ctx) {
        var cid = channelOf(ctx);
        var gid = guildOfChannel(cid);
        if (!gid) { toast("Use this in a server"); return; }
        toast("Loading channels...");
        fetchRemoteChannels(gid).catch(function () { return channelsOf(gid); }).then(function (all) {
          var lines = orderedChannels(gid, all).map(function (o) {
            return (o.indent ? "   " : "") + (CH_MARK[o.ch.type] || "#") + " " + (o.ch.name || o.ch.id) + (canView(gid, o.ch) ? "" : "  [hidden]");
          });
          var chunk = "";
          lines.forEach(function (l) {
            if (chunk.length + l.length > 1800) { sendLocal(cid, chunk, "Channels"); chunk = ""; }
            chunk += l + "\n";
          });
          if (chunk) sendLocal(cid, chunk, "Channels");
        }).catch(function (e) { toast("Channels: " + errText(e)); });
      }
    });

    add({
      name: "switch",
      description: "Switch to a saved account (nickname or username), see the Accounts tab",
      options: [
        { name: "account", description: "Nickname or username of a saved account", type: 3, required: true }
      ],
      execute: function (args) {
        var q = String(argOf(args, "account") || "");
        var a = acctFind(q);
        if (!a) { toast("No saved account matches \"" + q + "\""); return; }
        acctSwitch(a).catch(function (e) { toast(errText(e)); });
      }
    });

    add({
      name: "fakeping",
      description: "Post mentions of every role in this server that notify nobody",
      options: [{ name: "everyone", description: "Also write @everyone and @here (still no ping)", type: 5, required: false }],
      execute: function (args, ctx) {
        var ev = argOf(args, "everyone");
        if (ev !== undefined) S().fakePing.everyone = isTrue(ev);
        fakePingAll(channelOf(ctx)).then(function (r) { toast("Posted " + r.messages + " message(s) for " + r.roles + " roles"); }).catch(function (e) { toast("Fake ping: " + errText(e)); });
      }
    });

    add({
      name: "stoppurge",
      description: "Stop a running /purge",
      options: [],
      execute: function () {
        toast(stopPurge() ? "Stopping" : "Nothing is running");
      }
    });
  }


  /* ================= UI building blocks ================= */

  var UI = null;

  function getUI() {
    if (UI) return UI;
    var React = V.metro.common.React;
    var RN = V.metro.common.ReactNative;
    var h = React.createElement;
    var RAW = (V.ui && V.ui.semanticColors) || {};
    function pick(names, fallback) {
      for (var i = 0; i < names.length; i++) if (RAW[names[i]] !== undefined && RAW[names[i]] !== null) return RAW[names[i]];
      return fallback;
    }
    var SC = {
      TEXT_NORMAL: pick(["TEXT_NORMAL", "TEXT_DEFAULT", "TEXT_PRIMARY"], "#dbdee1"),
      TEXT_MUTED: pick(["TEXT_MUTED", "TEXT_SECONDARY"], "#949ba4"),
      HEADER_PRIMARY: pick(["HEADER_PRIMARY", "TEXT_STRONG", "TEXT_DEFAULT"], "#f2f3f5"),
      BACKGROUND_SECONDARY: pick(["BACKGROUND_SECONDARY", "BACKGROUND_MOD_NORMAL", "CARD_PRIMARY_BG", "BACKGROUND_SURFACE_HIGH"], "#2b2d31"),
      BACKGROUND_TERTIARY: pick(["BACKGROUND_TERTIARY", "BACKGROUND_MOD_STRONG", "BACKGROUND_SURFACE_HIGHEST", "BACKGROUND_BASE_LOWER"], "#1e1f22")
    };
    diag.colors = Object.keys(SC).map(function (k) { return k + ":" + (RAW[k] !== undefined ? "ok" : "fallback"); }).join(" ");
    var st = V.metro.common.stylesheet.createThemedStyleSheet({
      page: { padding: 12, paddingBottom: 60 },
      card: { backgroundColor: SC.BACKGROUND_SECONDARY, borderRadius: 14, padding: 14, marginBottom: 12 },
      cardTitle: { color: SC.HEADER_PRIMARY, fontSize: 16, fontWeight: "800", marginBottom: 2 },
      cardSub: { color: SC.TEXT_MUTED, fontSize: 12, marginBottom: 10 },
      label: { color: SC.TEXT_NORMAL, fontSize: 14, fontWeight: "600" },
      desc: { color: SC.TEXT_MUTED, fontSize: 12, marginTop: 2 },
      text: { color: SC.TEXT_NORMAL, fontSize: 14 },
      muted: { color: SC.TEXT_MUTED, fontSize: 12 },
      small: { color: SC.TEXT_MUTED, fontSize: 11, marginBottom: 4, marginTop: 8, fontWeight: "700", textTransform: "uppercase" },
      row: { flexDirection: "row", alignItems: "center", justifyContent: "space-between", paddingVertical: 8 },
      rowText: { flex: 1, paddingRight: 12 },
      input: { color: SC.TEXT_NORMAL, backgroundColor: SC.BACKGROUND_TERTIARY, borderRadius: 10, paddingHorizontal: 12, paddingVertical: 10, fontSize: 14 },
      inputMulti: { minHeight: 80, textAlignVertical: "top" },
      chips: { flexDirection: "row", flexWrap: "wrap" },
      chip: { backgroundColor: SC.BACKGROUND_TERTIARY, borderRadius: 16, paddingHorizontal: 12, paddingVertical: 7, marginRight: 6, marginBottom: 6 },
      chipOn: { backgroundColor: ACCENT },
      chipText: { color: SC.TEXT_NORMAL, fontSize: 13, fontWeight: "600" },
      chipTextOn: { color: "#ffffff" },
      btn: { backgroundColor: SC.BACKGROUND_TERTIARY, borderRadius: 10, paddingHorizontal: 14, paddingVertical: 10, marginRight: 8, marginBottom: 8, alignItems: "center" },
      btnPrimary: { backgroundColor: ACCENT },
      btnDanger: { backgroundColor: "#ed4245" },
      btnText: { color: SC.TEXT_NORMAL, fontSize: 14, fontWeight: "700" },
      btnTextOn: { color: "#ffffff", fontSize: 14, fontWeight: "700" },
      tabs: { paddingHorizontal: 10, paddingTop: 10, paddingBottom: 4 },
      tab: { paddingHorizontal: 14, paddingVertical: 8, borderRadius: 18, marginRight: 8, backgroundColor: SC.BACKGROUND_SECONDARY },
      tabOn: { backgroundColor: ACCENT },
      tabText: { color: SC.TEXT_NORMAL, fontSize: 14, fontWeight: "700" },
      tabTextOn: { color: "#ffffff", fontSize: 14, fontWeight: "700" },
      avatar: { width: 36, height: 36, borderRadius: 18, backgroundColor: SC.BACKGROUND_TERTIARY, alignItems: "center", justifyContent: "center", marginRight: 10, overflow: "hidden" },
      avatarImg: { width: 36, height: 36 },
      avatarText: { color: SC.TEXT_NORMAL, fontWeight: "800", fontSize: 14 },
      listRow: { flexDirection: "row", alignItems: "center", paddingVertical: 9, borderBottomWidth: 1, borderBottomColor: SC.BACKGROUND_TERTIARY },
      badge: { borderRadius: 8, paddingHorizontal: 7, paddingVertical: 2, marginLeft: 6, backgroundColor: SC.BACKGROUND_TERTIARY },
      badgeText: { fontSize: 10, fontWeight: "800", color: SC.TEXT_NORMAL },
      preview: { backgroundColor: "#1e1f22", borderRadius: 12, padding: 12, marginBottom: 12, flexDirection: "row" },
      previewImg: { width: 64, height: 64, borderRadius: 8, backgroundColor: "#2b2d31", marginRight: 12 },
      pvHead: { color: "#b5bac1", fontSize: 11, fontWeight: "800", textTransform: "uppercase", marginBottom: 3 },
      pvName: { color: "#f2f3f5", fontSize: 15, fontWeight: "800" },
      pvLine: { color: "#dbdee1", fontSize: 13, marginTop: 1 },
      pvBtn: { borderWidth: 1, borderColor: "#4e5058", borderRadius: 6, paddingVertical: 6, alignItems: "center", marginTop: 8 },
      pvBtnText: { color: "#f2f3f5", fontSize: 12, fontWeight: "700" },
      key: { flex: 1, margin: 3, paddingVertical: 14, borderRadius: 10, alignItems: "center", backgroundColor: SC.BACKGROUND_TERTIARY },
      keyOp: { backgroundColor: ACCENT },
      keyText: { color: SC.TEXT_NORMAL, fontSize: 18, fontWeight: "700" },
      keyTextOn: { color: "#ffffff", fontSize: 18, fontWeight: "700" },
      bigNum: { color: SC.HEADER_PRIMARY, fontSize: 28, fontWeight: "800", textAlign: "right" },
      good: { color: "#3ba55d" },
      bad: { color: "#ed4245" }
    });

    var c = {};

    c.Card = function (p) {
      return h(RN.View, { style: [st.card, p.style] },
        p.title ? h(RN.Text, { style: st.cardTitle }, p.title) : null,
        p.sub ? h(RN.Text, { style: st.cardSub }, p.sub) : null,
        p.children);
    };

    c.Label = function (p) {
      return h(RN.Text, { style: st.small }, p.text);
    };

    c.Toggle = function (p) {
      return h(RN.View, { style: st.row },
        h(RN.View, { style: st.rowText },
          h(RN.Text, { style: st.label }, p.label),
          p.desc ? h(RN.Text, { style: st.desc }, p.desc) : null),
        h(RN.Switch, { value: Boolean(p.value), onValueChange: p.onChange }));
    };

    c.Field = function (p) {
      return h(RN.View, { style: { marginBottom: 6 } },
        p.label ? h(RN.Text, { style: st.small }, p.label) : null,
        h(RN.TextInput, {
          style: [st.input, p.multiline ? st.inputMulti : null],
          value: p.value == null ? "" : String(p.value),
          onChangeText: p.onChange,
          placeholder: p.placeholder,
          placeholderTextColor: SC.TEXT_MUTED,
          multiline: Boolean(p.multiline),
          keyboardType: p.keyboardType,
          autoCapitalize: "none",
          autoCorrect: false
        }));
    };

    c.Chip = function (p) {
      return h(RN.TouchableOpacity, { style: [st.chip, p.on ? st.chipOn : null], onPress: p.onPress },
        h(RN.Text, { style: [st.chipText, p.on ? st.chipTextOn : null] }, p.label));
    };

    c.Chips = function (p) {
      return h(RN.View, { style: st.chips }, p.items.map(function (it) {
        return h(c.Chip, { key: String(it.value), label: it.label, on: p.value === it.value, onPress: function () { p.onChange(it.value); } });
      }));
    };

    c.Btn = function (p) {
      return h(RN.TouchableOpacity, { style: [st.btn, p.primary ? st.btnPrimary : null, p.danger ? st.btnDanger : null, p.style], onPress: p.onPress, disabled: p.disabled },
        h(RN.Text, { style: p.primary || p.danger ? st.btnTextOn : st.btnText }, p.label));
    };

    c.BtnRow = function (p) {
      return h(RN.View, { style: { flexDirection: "row", flexWrap: "wrap", marginTop: 6 } }, p.children);
    };

    c.Avatar = function (p) {
      var initial = String(p.name || "?").replace(/^[@#]/, "").charAt(0).toUpperCase() || "?";
      return h(RN.View, { style: st.avatar },
        p.uri ? h(RN.Image, { source: { uri: p.uri }, style: st.avatarImg }) : h(RN.Text, { style: st.avatarText }, initial));
    };

    c.Badge = function (p) {
      return h(RN.View, { style: [st.badge, p.color ? { backgroundColor: p.color } : null] },
        h(RN.Text, { style: [st.badgeText, p.color ? { color: "#ffffff" } : null] }, p.text));
    };

    c.Tabs = function (p) {
      return h(RN.ScrollView, { horizontal: true, showsHorizontalScrollIndicator: false, style: { flexGrow: 0 }, contentContainerStyle: st.tabs },
        p.items.map(function (it) {
          var on = p.value === it.value;
          return h(RN.TouchableOpacity, { key: it.value, style: [st.tab, on ? st.tabOn : null], onPress: function () { p.onChange(it.value); } },
            h(RN.Text, { style: on ? st.tabTextOn : st.tabText }, it.label));
        }));
    };

    UI = { React: React, RN: RN, h: h, SC: SC, st: st, c: c };
    return UI;
  }

  function currentChannelId() {
    try {
      var st = stores();
      return st.selected && st.selected.getChannelId ? st.selected.getChannelId() : null;
    } catch (e) {
      return null;
    }
  }

  function channelLabel(id) {
    try {
      var ch = stores().channel.getChannel(id);
      if (!ch) return "no channel open";
      return (ch.name ? "#" + ch.name : "this chat");
    } catch (e) {
      return "no channel open";
    }
  }

  function confirmThen(title, content, confirmText, fn) {
    if (V.ui && V.ui.alerts && V.ui.alerts.showConfirmationAlert) {
      V.ui.alerts.showConfirmationAlert({ title: title, content: content, confirmText: confirmText, confirmColor: "red", onConfirm: fn, cancelText: "Cancel" });
    } else {
      fn();
    }
  }


  /* ================= tab: status (rich presence + custom status) ================= */

  function activityTypeLabel(t) {
    for (var i = 0; i < ACTIVITY_TYPES.length; i++) if (ACTIVITY_TYPES[i][0] === t) return ACTIVITY_TYPES[i][1];
    return "Playing";
  }

  function StatusTab() {
    var U = getUI();
    var h = U.h, RN = U.RN, c = U.c, st = U.st, React = U.React;
    var tickState = React.useState(0);
    var busyState = React.useState("");
    var advState = React.useState(false);
    var bump = function () { tickState[1](function (x) { return x + 1; }); };
    var a = S().activity;
    var status = S().status;

    function setA(k) { return function (v) { a[k] = v; bump(); }; }
    function setS(k) { return function (v) { status[k] = v; bump(); }; }

    function run(label, promise, okMsg) {
      busyState[1](label);
      promise.then(function () { toast(okMsg); bump(); }).catch(function (e) { toast(label + ": " + errText(e)); }).then(function () { busyState[1](""); });
    }

    var typeItems = ACTIVITY_TYPES.map(function (t) { return { value: t[0], label: t[1] }; });
    var timeItems = [{ value: "none", label: "None" }, { value: "elapsed", label: "Elapsed" }, { value: "custom", label: "From date" }];
    var expItems = [{ value: "never", label: "Never" }, { value: "30m", label: "30 min" }, { value: "1h", label: "1 hour" }, { value: "4h", label: "4 hours" }, { value: "today", label: "Today" }];

    var previewImg = /^https?:\/\//i.test(a.largeImage || "") ? a.largeImage : null;
    var btns = [];
    if (a.btn1Label) btns.push(a.btn1Label);
    if (a.btn2Label) btns.push(a.btn2Label);

    var preview = h(RN.View, { style: st.preview },
      previewImg ? h(RN.Image, { source: { uri: previewImg }, style: st.previewImg }) : h(RN.View, { style: st.previewImg }),
      h(RN.View, { style: { flex: 1 } },
        h(RN.Text, { style: st.pvHead }, activityTypeLabel(a.type) + (a.enabled ? "  -  live" : "  -  preview")),
        h(RN.Text, { style: st.pvName }, a.name || "Activity name"),
        a.details ? h(RN.Text, { style: st.pvLine }, a.details) : null,
        a.state ? h(RN.Text, { style: st.pvLine }, a.state) : null,
        a.timeMode !== "none" ? h(RN.Text, { style: st.pvLine }, a.timeMode === "elapsed" ? "00:00 elapsed" : "elapsed since " + (a.customStart || "...")) : null,
        btns.map(function (b, i) {
          return h(RN.View, { key: "b" + i, style: st.pvBtn }, h(RN.Text, { style: st.pvBtnText }, b));
        })));

    var profiles = S().profiles;

    return h(RN.View, null,
      h(c.Card, { title: "Activity", sub: "Shows as your game / activity on your profile." },
        preview,
        h(c.Label, { text: "Type" }),
        h(c.Chips, { items: typeItems, value: a.type, onChange: setA("type") }),
        h(c.Field, { label: "Name", value: a.name, onChange: setA("name"), placeholder: "What you are playing" }),
        h(c.Field, { label: "Details (top line)", value: a.details, onChange: setA("details"), placeholder: "Optional" }),
        h(c.Field, { label: "State (second line)", value: a.state, onChange: setA("state"), placeholder: "Optional" }),
        a.type === 1 ? h(c.Field, { label: "Stream link", value: a.url, onChange: setA("url"), placeholder: "https://twitch.tv/..." }) : null,
        h(c.Label, { text: "Timer" }),
        h(c.Chips, { items: timeItems, value: a.timeMode, onChange: setA("timeMode") }),
        a.timeMode === "custom" ? h(c.Field, { label: "Start (date and time)", value: a.customStart, onChange: setA("customStart"), placeholder: "2026-11-28 14:30" }) : null,
        h(c.Field, { label: "Large image (link or asset key)", value: a.largeImage, onChange: setA("largeImage"), placeholder: "https://..." }),
        h(c.Field, { label: "Large image text", value: a.largeText, onChange: setA("largeText") }),
        h(c.Field, { label: "Small image (link or asset key)", value: a.smallImage, onChange: setA("smallImage"), placeholder: "https://..." }),
        h(c.Field, { label: "Small image text", value: a.smallText, onChange: setA("smallText") }),
        h(c.Field, { label: "Button 1 label", value: a.btn1Label, onChange: setA("btn1Label") }),
        h(c.Field, { label: "Button 1 link", value: a.btn1Url, onChange: setA("btn1Url"), placeholder: "https://..." }),
        h(c.Field, { label: "Button 2 label", value: a.btn2Label, onChange: setA("btn2Label") }),
        h(c.Field, { label: "Button 2 link", value: a.btn2Url, onChange: setA("btn2Url"), placeholder: "https://..." }),
        h(c.BtnRow, null,
          h(c.Btn, { label: busyState[0] === "Apply" ? "Applying..." : (a.enabled ? "Update" : "Apply"), primary: true, onPress: function () { run("Apply", applyActivity(), "Activity applied"); } }),
          h(c.Btn, { label: "Clear", onPress: function () { clearActivity(); bump(); toast("Activity cleared"); } }),
          h(c.Btn, { label: "Save profile", onPress: function () {
            var copy2 = JSON.parse(JSON.stringify(a));
            copy2.enabled = false;
            profiles.push({ id: uid(), name: a.name || "Untitled", data: copy2 });
            bump();
            toast("Saved");
          } })),
        h(RN.TouchableOpacity, { onPress: function () { advState[1](!advState[0]); } },
          h(RN.Text, { style: [st.muted, { marginTop: 6 }] }, advState[0] ? "Hide advanced" : "Advanced")),
        advState[0] ? h(c.Field, { label: "Application ID (needed for images and buttons)", value: a.appId, onChange: setA("appId"), placeholder: DEFAULT_APP_ID + " (default)" }) : null,
        h(RN.Text, { style: st.desc }, "Buttons and images only show for other people. Your own view of your profile hides your buttons.")),

      profiles.length ? h(c.Card, { title: "Saved profiles", sub: "Tap to load into the editor." },
        profiles.map(function (p) {
          return h(RN.View, { key: p.id, style: st.listRow },
            h(RN.TouchableOpacity, { style: { flex: 1 }, onPress: function () {
              var d = JSON.parse(JSON.stringify(p.data));
              for (var k in d) a[k] = d[k];
              a.enabled = false;
              bump();
              toast("Loaded " + p.name);
            } },
              h(RN.Text, { style: st.label }, p.name),
              h(RN.Text, { style: st.desc }, activityTypeLabel(p.data.type) + (p.data.details ? " - " + clip(p.data.details, 40) : ""))),
            h(c.Btn, { label: "Delete", style: { marginRight: 0, marginBottom: 0 }, onPress: function () {
              var i = profiles.indexOf(p);
              if (i !== -1) profiles.splice(i, 1);
              bump();
            } }));
        })) : null,

      h(c.Card, { title: "Custom status", sub: "The text under your name." },
        h(c.Field, { label: "Emoji (one emoji or <:name:id>)", value: status.emoji, onChange: setS("emoji") }),
        h(c.Field, { label: "Text", value: status.text, onChange: setS("text"), placeholder: "What is on your mind" }),
        h(c.Label, { text: "Clear after" }),
        h(c.Chips, { items: expItems, value: status.expiry, onChange: setS("expiry") }),
        h(c.BtnRow, null,
          h(c.Btn, { label: busyState[0] === "Status" ? "Applying..." : "Set status", primary: true, onPress: function () { run("Status", applyStatus(), "Status updated"); } }),
          h(c.Btn, { label: "Clear status", onPress: function () { run("Status", clearStatus(), "Status cleared"); } }))));
  }


  /* ================= tab: auto react ================= */

  function ReactTab() {
    var U = getUI();
    var h = U.h, RN = U.RN, c = U.c, st = U.st, React = U.React;
    var tick = React.useState(0);
    var draft = React.useState({ userId: "", emojis: "", chance: "100", delayMin: "0.8", delayMax: "2.5", scope: "all", scopeId: "" });
    var bump = function () { tick[1](function (x) { return x + 1; }); };
    var d = draft[0];
    var rules = S().rules;

    function setD(k) {
      return function (v) {
        var n = {};
        for (var key in d) n[key] = d[key];
        n[k] = v;
        draft[1](n);
      };
    }

    function useCurrent() {
      var cid = currentChannelId();
      var st2 = stores();
      var ch = cid && st2.channel ? st2.channel.getChannel(cid) : null;
      if (!ch) { toast("Open a channel first"); return; }
      var n = {};
      for (var key in d) n[key] = d[key];
      n.scope = d.scope === "guild" ? "guild" : "channel";
      n.scopeId = n.scope === "guild" ? (ch.guild_id || ch.guildId || "") : ch.id;
      if (!n.scopeId) { n.scope = "all"; toast("This chat is not in a server"); }
      draft[1](n);
    }

    function addRule() {
      var uidv = String(d.userId || "").replace(/[^0-9]/g, "");
      if (uidv.length < 15) { toast("User ID looks wrong (it is a long number)"); return; }
      var em = parseEmojis(d.emojis);
      if (!em.length) { toast("Add at least one emoji"); return; }
      var dmin = Math.max(0.3, num(d.delayMin, 0.8));
      var dmax = Math.max(dmin, num(d.delayMax, 2.5));
      rules.push({
        id: uid(),
        enabled: true,
        userId: uidv,
        emojis: d.emojis,
        chance: Math.max(1, Math.min(100, Math.floor(num(d.chance, 100)))),
        delayMin: dmin,
        delayMax: dmax,
        scope: d.scope,
        scopeId: d.scope === "all" ? "" : d.scopeId
      });
      draft[1]({ userId: "", emojis: d.emojis, chance: d.chance, delayMin: d.delayMin, delayMax: d.delayMax, scope: "all", scopeId: "" });
      bump();
      toast("Rule added");
    }

    var scopeItems = [{ value: "all", label: "Everywhere" }, { value: "guild", label: "This server" }, { value: "channel", label: "This channel" }];

    return h(RN.View, null,
      h(c.Card, { title: "Auto react", sub: "Reacts to new messages from chosen users, with a human-like delay." },
        h(c.Toggle, { label: "Enabled", desc: "Master switch for all rules", value: S().autoReactEnabled, onChange: function (v) { S().autoReactEnabled = v; bump(); } }),
        h(RN.Text, { style: st.desc }, "Max 20 reactions per minute. Only reacts to messages younger than 2 minutes. Reacted: " + diag.reactCount + (diag.lastReact ? " (last " + diag.lastReact + ")" : ""))),

      h(c.Card, { title: "New rule" },
        h(c.Field, { label: "User ID", value: d.userId, onChange: setD("userId"), placeholder: "Long press a user > Copy User ID", keyboardType: "numeric" }),
        h(c.Field, { label: "Emojis (space separated)", value: d.emojis, onChange: setD("emojis"), placeholder: "\ud83d\udd25 \ud83d\ude02 or <:name:id>" }),
        h(c.Field, { label: "Chance in % (1 to 100)", value: d.chance, onChange: setD("chance"), keyboardType: "numeric" }),
        h(c.Field, { label: "Delay min (seconds)", value: d.delayMin, onChange: setD("delayMin"), keyboardType: "numeric" }),
        h(c.Field, { label: "Delay max (seconds)", value: d.delayMax, onChange: setD("delayMax"), keyboardType: "numeric" }),
        h(c.Label, { text: "Where" }),
        h(c.Chips, { items: scopeItems, value: d.scope, onChange: function (v) {
          if (v === "all") { var n = {}; for (var key in d) n[key] = d[key]; n.scope = "all"; n.scopeId = ""; draft[1](n); }
          else { var n2 = {}; for (var k2 in d) n2[k2] = d[k2]; n2.scope = v; draft[1](n2); useCurrentFor(v); }
        } }),
        d.scope !== "all" ? h(RN.Text, { style: st.desc }, d.scopeId ? "Bound to id " + d.scopeId : "Open a channel, then tap the button below") : null,
        h(c.BtnRow, null,
          d.scope !== "all" ? h(c.Btn, { label: "Use current channel", onPress: useCurrent }) : null,
          h(c.Btn, { label: "Add rule", primary: true, onPress: addRule }))),

      rules.length ? h(c.Card, { title: "Rules (" + rules.length + ")" },
        rules.map(function (r) {
          var u = userLabel(r.userId);
          var where = r.scope === "guild" ? "server" : r.scope === "channel" ? "channel" : "everywhere";
          return h(RN.View, { key: r.id, style: st.listRow },
            h(c.Avatar, { name: u.name, uri: u.avatar }),
            h(RN.View, { style: { flex: 1 } },
              h(RN.Text, { style: st.label }, u.name),
              h(RN.Text, { style: st.desc }, r.emojis + "  -  " + r.chance + "%  -  " + r.delayMin + "-" + r.delayMax + "s  -  " + where)),
            h(RN.Switch, { value: r.enabled !== false, onValueChange: function (v) { r.enabled = v; bump(); } }),
            h(c.Btn, { label: "X", style: { marginLeft: 8, marginRight: 0, marginBottom: 0, paddingHorizontal: 11 }, onPress: function () {
              var i = rules.indexOf(r);
              if (i !== -1) rules.splice(i, 1);
              bump();
            } }));
        })) : null);

    function useCurrentFor(kind) {
      var cid = currentChannelId();
      var st2 = stores();
      var ch = cid && st2.channel ? st2.channel.getChannel(cid) : null;
      if (!ch) return;
      var id = kind === "guild" ? (ch.guild_id || ch.guildId || "") : ch.id;
      var n = {};
      for (var key in d) n[key] = d[key];
      n.scope = kind;
      n.scopeId = id || "";
      draft[1](n);
    }
  }

  /* ================= tab: tools ================= */

  var KEYS = [
    ["C", "(", ")", "/"],
    ["7", "8", "9", "*"],
    ["4", "5", "6", "-"],
    ["1", "2", "3", "+"],
    ["0", ".", "<", "="]
  ];

  function CalcCard() {
    var U = getUI();
    var h = U.h, RN = U.RN, c = U.c, st = U.st, React = U.React;
    var exprS = React.useState("");
    var resS = React.useState("");
    var expr = exprS[0];

    function evalNow(e) {
      try {
        var v = calcEval(e, S().degrees);
        var t = formatNumber(v);
        resS[1](t);
        return t;
      } catch (err) {
        resS[1]("");
        toast("Calc: " + errText(err));
        return null;
      }
    }

    function press(k) {
      if (k === "C") { exprS[1](""); resS[1](""); return; }
      if (k === "<") { exprS[1](expr.slice(0, -1)); return; }
      if (k === "=") { if (expr) evalNow(expr); return; }
      exprS[1](expr + k);
    }

    return h(c.Card, { title: "Calculator", sub: "Also supports sqrt(), sin(), 15% of 80, 5!, pi, e" },
      h(RN.Text, { style: [st.bigNum, { opacity: 0.6, fontSize: 16 }] }, expr || " "),
      h(RN.Text, { style: st.bigNum }, resS[0] || "0"),
      h(c.Field, { value: expr, onChange: function (v) { exprS[1](v); }, placeholder: "Type here or use the keys" }),
      KEYS.map(function (row, i) {
        return h(RN.View, { key: "r" + i, style: { flexDirection: "row" } }, row.map(function (k) {
          var op = k === "=" || k === "+" || k === "-" || k === "*" || k === "/";
          return h(RN.TouchableOpacity, { key: k, style: [st.key, op ? st.keyOp : null], onPress: function () { press(k); } },
            h(RN.Text, { style: op ? st.keyTextOn : st.keyText }, k === "*" ? "x" : k));
        }));
      }),
      h(c.BtnRow, null,
        h(c.Btn, { label: S().degrees ? "Degrees" : "Radians", onPress: function () { S().degrees = !S().degrees; exprS[1](expr + ""); } }),
        h(c.Btn, { label: "Copy result", onPress: function () { if (resS[0]) copy(resS[0]); } }),
        h(c.Btn, { label: "Send to chat", onPress: function () {
          var cid = currentChannelId();
          var r = resS[0] || evalNow(expr);
          if (!cid || !r) { toast("Open a channel and calculate first"); return; }
          sendPublic(cid, expr.trim() + " = " + r).catch(function (e) { toast(errText(e)); });
        } })));
  }

  function ConvertCard() {
    var U = getUI();
    var h = U.h, RN = U.RN, c = U.c, st = U.st, React = U.React;
    var qS = React.useState("10 km to mi");
    var outS = React.useState("");
    var busyS = React.useState(false);
    return h(c.Card, { title: "Converter", sub: "Units, temperature and currencies (live rates). Example: 70 F to C, 20 USD to EUR" },
      h(c.Field, { value: qS[0], onChange: qS[1], placeholder: "10 km to mi" }),
      outS[0] ? h(RN.Text, { style: [st.bigNum, { fontSize: 22 }] }, outS[0]) : null,
      h(c.BtnRow, null,
        h(c.Btn, { label: busyS[0] ? "Converting..." : "Convert", primary: true, onPress: function () {
          var p = parseConversion(qS[0]);
          if (!p) { toast("Use the form: 10 km to mi"); return; }
          busyS[1](true);
          convertUnits(p.value, p.from, p.to).then(function (v) {
            outS[1](formatNumber(p.value) + " " + p.from + " = " + formatNumber(v) + " " + p.to);
          }).catch(function (e) { toast("Convert: " + errText(e)); }).then(function () { busyS[1](false); });
        } }),
        outS[0] ? h(c.Btn, { label: "Copy", onPress: function () { copy(outS[0]); } }) : null));
  }

  function TranslateCard() {
    var U = getUI();
    var h = U.h, RN = U.RN, c = U.c, st = U.st, React = U.React;
    var tS = React.useState("");
    var outS = React.useState("");
    var detS = React.useState("");
    var busyS = React.useState(false);
    var tick = React.useState(0);
    var quick = ["en", "fr", "es", "de", "ru", "ar", "pt", "it", "ja"];
    return h(c.Card, { title: "Translator", sub: "Target: " + (langName(S().translateTarget) || S().translateTarget) },
      h(c.Chips, { items: quick.map(function (q) { return { value: q, label: q.toUpperCase() }; }), value: S().translateTarget, onChange: function (v) { S().translateTarget = v; tick[1](function (x) { return x + 1; }); } }),
      h(c.Field, { value: tS[0], onChange: tS[1], placeholder: "Text to translate", multiline: true }),
      outS[0] ? h(RN.Text, { style: [st.text, { marginTop: 4 }] }, outS[0]) : null,
      detS[0] ? h(RN.Text, { style: st.desc }, "Detected: " + detS[0]) : null,
      h(c.BtnRow, null,
        h(c.Btn, { label: busyS[0] ? "Translating..." : "Translate", primary: true, onPress: function () {
          if (!tS[0].trim()) return;
          busyS[1](true);
          translateText(tS[0], S().translateTarget).then(function (r) {
            outS[1](r.text);
            detS[1](r.from && r.from !== "auto" ? (langName(r.from) || r.from) : "");
          }).catch(function (e) { toast("Translate: " + errText(e)); }).then(function () { busyS[1](false); });
        } }),
        outS[0] ? h(c.Btn, { label: "Copy", onPress: function () { copy(outS[0]); } }) : null,
        outS[0] ? h(c.Btn, { label: "Send to chat", onPress: function () {
          var cid = currentChannelId();
          if (!cid) { toast("Open a channel first"); return; }
          sendPublic(cid, outS[0]).catch(function (e) { toast(errText(e)); });
        } }) : null));
  }

  function SpamPurgeCard() {
    var U = getUI();
    var h = U.h, RN = U.RN, c = U.c, st = U.st, React = U.React;
    var textS = React.useState("");
    var countS = React.useState("5");
    var delayS = React.useState(String(S().spamMinDelay));
    var pcS = React.useState("10");
    var pwS = React.useState("");
    var tick = React.useState(0);
    var bump = function () { tick[1](function (x) { return x + 1; }); };
    var sp = spamState();
    var cid = currentChannelId();

    React.useEffect(function () {
      var iv = setInterval(bump, 1000);
      return function () { clearInterval(iv); };
    }, []);

    return h(c.Card, { title: "Spam and purge", sub: "Acts in the channel you have open now: " + channelLabel(cid) },
      h(c.Field, { label: "Message", value: textS[0], onChange: textS[1], multiline: true }),
      h(c.Field, { label: "Count (max " + S().spamMaxCount + ")", value: countS[0], onChange: countS[1], keyboardType: "numeric" }),
      h(c.Field, { label: "Seconds between (min " + S().spamMinDelay + ")", value: delayS[0], onChange: delayS[1], keyboardType: "numeric" }),
      sp ? h(RN.Text, { style: st.desc }, "Running: " + sp.sent + "/" + sp.total) : null,
      h(c.BtnRow, null,
        h(c.Btn, { label: "Start spam", primary: true, disabled: Boolean(sp), onPress: function () {
          startSpam(currentChannelId(), textS[0], countS[0], delayS[0]).then(function (r) {
            toast(r.error ? "Stopped after " + r.sent + ": " + r.error : (r.stopped ? "Stopped at " : "Sent ") + r.sent + "/" + r.total);
            bump();
          }).catch(function (e) { toast("Spam: " + errText(e)); });
          bump();
        } }),
        h(c.Btn, { label: "Stop", danger: true, onPress: function () { toast(stopSpam() ? "Stopping" : "Nothing running"); } })),

      h(c.Label, { text: "Purge your own messages" }),
      h(c.Field, { label: "How many (max " + S().purgeMax + ")", value: pcS[0], onChange: pcS[1], keyboardType: "numeric" }),
      h(c.Field, { label: "Only containing (optional)", value: pwS[0], onChange: pwS[1] }),
      h(c.BtnRow, null,
        h(c.Btn, { label: "Purge", danger: true, onPress: function () {
          var ch = currentChannelId();
          if (!ch) { toast("Open a channel first"); return; }
          var n = Math.min(Math.floor(num(pcS[0], 1)), S().purgeMax);
          confirmThen("Delete up to " + n + " messages?", "Your own latest messages in " + channelLabel(ch) + " will be deleted. This cannot be undone.", "Delete", function () {
            toast("Purging...");
            purgeOwn(ch, n, pwS[0]).then(function (r) {
              toast("Deleted " + r.deleted + " of " + r.found + (r.stopped ? " (stopped)" : ""));
            }).catch(function (e) { toast("Purge: " + errText(e)); });
          });
        } }),
        h(c.Btn, { label: "Stop", onPress: function () { toast(stopPurge() ? "Stopping" : "Nothing running"); } })));
  }

  function ToolsTab() {
    var U = getUI();
    var h = U.h, RN = U.RN;
    return h(RN.View, null,
      h(CalcCard, null),
      h(ConvertCard, null),
      h(TranslateCard, null),
      h(SpamPurgeCard, null));
  }


  /* ================= tab: servers (channels, permissions, roles, members) ================= */

  function permBadges(h, c, bits) {
    var names = permList(bits);
    if (!names.length) return null;
    return names.map(function (n) { return h(c.Badge, { key: n, text: n }); });
  }

  function OverwriteBlock(p) {
    var U = getUI();
    var h = U.h, RN = U.RN, c = U.c, st = U.st;
    var ows = overwritesOf(p.ch);
    if (!ows.length) return h(RN.Text, { style: st.desc }, "No overwrites: this channel follows the category / server permissions.");
    return h(RN.View, null, ows.map(function (ow) {
      var allow = permList(ow.allow);
      var deny = permList(ow.deny);
      return h(RN.View, { key: ow.id, style: { marginBottom: 8 } },
        h(RN.Text, { style: st.label }, targetName(p.gid, ow) + (ow.isRole ? "" : "  (member)")),
        allow.length ? h(RN.View, { style: { flexDirection: "row", flexWrap: "wrap", marginTop: 3 } },
          h(RN.Text, { style: [st.desc, st.good, { marginRight: 4 }] }, "Allow:"),
          allow.map(function (n) { return h(c.Badge, { key: "a" + n, text: n, color: "#3ba55d" }); })) : null,
        deny.length ? h(RN.View, { style: { flexDirection: "row", flexWrap: "wrap", marginTop: 3 } },
          h(RN.Text, { style: [st.desc, st.bad, { marginRight: 4 }] }, "Deny:"),
          deny.map(function (n) { return h(c.Badge, { key: "d" + n, text: n, color: "#ed4245" }); })) : null);
    }));
  }

  function ChannelsView(p) {
    var U = getUI();
    var h = U.h, RN = U.RN, c = U.c, st = U.st, React = U.React;
    var openS = React.useState(null);
    var onlyHidden = React.useState(false);
    var remoteS = React.useState(null);
    var busyS = React.useState(false);
    var list = orderedChannels(p.gid, remoteS[0]);
    var hiddenCount = 0;
    var rows = list.map(function (o) {
      var vis = canView(p.gid, o.ch);
      if (!vis) hiddenCount++;
      return { o: o, vis: vis };
    });
    if (onlyHidden[0]) rows = rows.filter(function (r) { return !r.vis; });

    return h(RN.View, null,
      h(RN.Text, { style: st.desc }, list.length + " channels" + (remoteS[0] ? " (from Discord's server)" : " (from your phone)") + ", " + hiddenCount + " you cannot see normally"),
      h(c.BtnRow, null,
        h(c.Btn, { label: busyS[0] ? "Loading..." : "Load all names from Discord", primary: true, onPress: function () {
          busyS[1](true);
          fetchRemoteChannels(p.gid).then(function (r) { remoteS[1](r); toast(r.length + " channels loaded"); }).catch(function (e) { toast("Could not load: " + errText(e)); }).then(function () { busyS[1](false); });
        } }),
        h(c.Btn, { label: "Copy all names", onPress: function () {
          copy(list.map(function (o) { return (o.indent ? "  " : "") + (CH_MARK[o.ch.type] || "#") + " " + (o.ch.name || o.ch.id); }).join("\n"));
        } })),
      h(c.Toggle, { label: "Only hidden", value: onlyHidden[0], onChange: onlyHidden[1] }),
      rows.map(function (r) {
        var ch = r.o.ch;
        var open = openS[0] === ch.id;
        var mark = CH_MARK[ch.type] || "#";
        return h(RN.View, { key: ch.id },
          h(RN.TouchableOpacity, { style: [st.listRow, { paddingLeft: 10 * r.o.indent * 2 }], onPress: function () { openS[1](open ? null : ch.id); } },
            h(RN.Text, { style: [st.label, { width: 26 }] }, mark),
            h(RN.View, { style: { flex: 1 } },
              h(RN.Text, { style: [st.label, r.vis ? null : { opacity: 0.75 }] }, ch.name || ch.id),
              h(RN.Text, { style: st.desc }, (CH_TYPES[ch.type] || "Channel") + (ch.nsfw ? "  -  NSFW" : ""))),
            r.vis ? null : h(c.Badge, { text: "HIDDEN", color: "#ed4245" })),
          open ? h(RN.View, { style: { paddingVertical: 8, paddingLeft: 10 * r.o.indent * 2 + 8 } },
            ch.topic ? h(RN.Text, { style: [st.text, { marginBottom: 6 }] }, clip(ch.topic, 200)) : null,
            h(RN.Text, { style: st.small }, "Permission overwrites"),
            h(OverwriteBlock, { gid: p.gid, ch: ch }),
            h(c.BtnRow, null,
              h(c.Btn, { label: "Copy ID", onPress: function () { copy(ch.id); } }),
              h(c.Btn, { label: "Copy name", onPress: function () { copy(ch.name || ch.id); } }))) : null);
      }));
  }

  function MemberRow(p) {
    var U = getUI();
    var h = U.h, RN = U.RN, st = U.st, c = U.c;
    var u = userLabel(p.id);
    return h(RN.TouchableOpacity, { style: st.listRow, onPress: function () { copy(p.id); } },
      h(c.Avatar, { name: u.name, uri: u.avatar }),
      h(RN.View, { style: { flex: 1 } },
        h(RN.Text, { style: st.label }, u.name),
        h(RN.Text, { style: st.desc }, p.id)));
  }

  /* members of one role: cache first, then the server's list of ids, then ask the gateway for profiles */
  function useRoleMembers(gid, rid) {
    var React = V.metro.common.React;
    var idsS = React.useState(function () { return membersWithRole(gid, rid).ids.map(String); });
    var stateS = React.useState("loading");
    var tick = React.useState(0);
    React.useEffect(function () {
      var dead = false;
      var info = membersWithRole(gid, rid);
      if (info.everyone) { stateS[1]("everyone"); return function () {}; }
      stateS[1]("loading");
      loadRoleMemberIds(gid, rid).then(function (ids) {
        if (dead) return;
        var merged = {};
        idsS[0].forEach(function (i) { merged[i] = true; });
        ids.forEach(function (i) { merged[i] = true; });
        var all = Object.keys(merged);
        idsS[1](all);
        stateS[1]("server");
        var unknown = all.filter(function (i) { return !userLabel(i).known; }).slice(0, 100);
        if (unknown.length) {
          askGatewayForMembers(gid, unknown);
          setTimeout(function () { if (!dead) tick[1](function (x) { return x + 1; }); }, 1800);
        }
      }).catch(function (e) {
        if (dead) return;
        stateS[1]("cache:" + errText(e));
      });
      return function () { dead = true; };
    }, [gid, rid]);
    return { ids: idsS[0], state: stateS[0] };
  }

  function RoleMembersBody(p) {
    var U = getUI();
    var h = U.h, RN = U.RN, st = U.st, c = U.c, React = U.React;
    var role = roleById(p.gid, p.rid);
    var q = React.useState("");
    var res = useRoleMembers(p.gid, p.rid);
    var perms = role ? permList(toBits(role.permissions)) : [];
    var color = roleColor(role);
    var shown = res.ids.filter(function (id) {
      if (!q[0]) return true;
      return userLabel(id).name.toLowerCase().indexOf(q[0].toLowerCase()) !== -1 || id.indexOf(q[0]) !== -1;
    });
    var note = "";
    if (res.state === "everyone") note = "Every member has this role.";
    else if (res.state === "loading") note = "Loading...";
    else if (res.state.indexOf("cache:") === 0) note = "Server list refused (" + res.state.slice(6) + "), showing members already loaded on your phone.";

    return h(RN.View, null,
      h(RN.View, { style: { flexDirection: "row", alignItems: "center", marginBottom: 4 } },
        h(RN.View, { style: { width: 14, height: 14, borderRadius: 7, backgroundColor: color || "#99aab5", marginRight: 8 } }),
        h(RN.Text, { style: st.cardTitle }, role ? role.name : "Role")),
      h(RN.Text, { style: st.desc }, res.state === "everyone" ? "All members" : res.ids.length + " member" + (res.ids.length === 1 ? "" : "s")),
      note ? h(RN.Text, { style: [st.desc, { marginTop: 4 }] }, note) : null,
      perms.length ? h(RN.View, { style: { marginTop: 8 } },
        h(RN.Text, { style: st.small }, "Role permissions"),
        h(RN.View, { style: { flexDirection: "row", flexWrap: "wrap" } }, perms.map(function (n) { return h(c.Badge, { key: n, text: n }); }))) : null,
      res.state !== "everyone" ? h(c.Field, { label: "Search", value: q[0], onChange: q[1], placeholder: "Name or ID" }) : null,
      shown.slice(0, 300).map(function (id) { return h(MemberRow, { key: id, id: id }); }),
      shown.length > 300 ? h(RN.Text, { style: st.desc }, "Showing the first 300") : null);
  }

  function RoleMembersSheet(p) {
    var U = getUI();
    var h = U.h, RN = U.RN;
    return h(RN.ScrollView, { style: { maxHeight: 560 }, contentContainerStyle: { padding: 16, paddingBottom: 40 } },
      h(RoleMembersBody, { gid: p.gid, rid: p.rid }));
  }

  function RolesView(p) {
    var U = getUI();
    var h = U.h, RN = U.RN, c = U.c, st = U.st, React = U.React;
    var openS = React.useState(null);
    var roles = rolesOf(p.gid);
    return h(RN.View, null,
      h(RN.Text, { style: st.desc }, roles.length + " roles. Tap one to see its permissions and members."),
      roles.map(function (r) {
        var open = openS[0] === r.id;
        var col = roleColor(r);
        return h(RN.View, { key: r.id },
          h(RN.TouchableOpacity, { style: st.listRow, onPress: function () { openS[1](open ? null : r.id); } },
            h(RN.View, { style: { width: 12, height: 12, borderRadius: 6, backgroundColor: col || "#99aab5", marginRight: 10 } }),
            h(RN.Text, { style: [st.label, { flex: 1 }] }, (r.id === p.gid ? "@everyone" : r.name)),
            r.hoist ? h(c.Badge, { text: "HOISTED" }) : null),
          open ? h(RN.View, { style: { paddingVertical: 8, paddingLeft: 22 } }, h(RoleMembersBody, { gid: p.gid, rid: r.id })) : null);
      }));
  }

  function ServersTab() {
    var U = getUI();
    var h = U.h, RN = U.RN, c = U.c, st = U.st, React = U.React;
    var tick = React.useState(0);
    var gidS = React.useState(null);
    var viewS = React.useState("channels");
    var qS = React.useState("");
    var bump = function () { tick[1](function (x) { return x + 1; }); };
    var guilds = guildList();
    var g = gidS[0] ? guildById(gidS[0]) : null;

    var head = h(c.Card, { title: "Hidden channels", sub: "Shows channels you do not have permission to view." },
      h(c.Toggle, { label: "View all channels", desc: "Makes locked channels appear in the list. Their messages are still blocked by Discord, so they may load empty.", value: S().showHidden, onChange: function (v) { S().showHidden = v; bump(); toast(v ? "On. Switch server or reopen the app to refresh the list." : "Off"); } }),
      S().showHidden ? h(c.BtnRow, null, h(c.Btn, { label: "Refresh channel list now", onPress: function () {
        try { refreshChannelList(); toast("Refreshed. If nothing changes, fully close and reopen the app."); } catch (e) { toast(errText(e)); }
      } })) : null,
      h(c.Toggle, { label: "Tap a role to see its members", desc: "Adds a members list when you tap a role pill on a profile", value: S().rolePills, onChange: function (v) { S().rolePills = v; bump(); } }),
      h(RN.Text, { style: st.desc }, "Role pill hook: " + diag.rolePill));

    if (!g) {
      var list = guilds.filter(function (x) { return !qS[0] || String(x.name).toLowerCase().indexOf(qS[0].toLowerCase()) !== -1; });
      return h(RN.View, null, head,
        h(c.Card, { title: "Server explorer", sub: "Pick a server to see every channel with its permissions and every role with its members." },
          h(c.Field, { value: qS[0], onChange: qS[1], placeholder: "Search servers" }),
          list.length ? list.map(function (x) {
            return h(RN.TouchableOpacity, { key: x.id, style: st.listRow, onPress: function () { gidS[1](x.id); } },
              h(c.Avatar, { name: x.name, uri: guildIconUrl(x) }),
              h(RN.Text, { style: [st.label, { flex: 1 }] }, x.name));
          }) : h(RN.Text, { style: st.desc }, guilds.length ? "No match" : "No servers found (GuildStore not available)")),
        h(BulkCard, null));
    }

    return h(RN.View, null, head,
      h(c.Card, { title: g.name, sub: "Explorer" },
        h(c.BtnRow, null,
          h(c.Btn, { label: "< Servers", onPress: function () { gidS[1](null); } }),
          h(c.Btn, { label: "Channels", primary: viewS[0] === "channels", onPress: function () { viewS[1]("channels"); } }),
          h(c.Btn, { label: "Roles", primary: viewS[0] === "roles", onPress: function () { viewS[1]("roles"); } })),
        viewS[0] === "channels" ? h(ChannelsView, { gid: g.id }) : h(RolesView, { gid: g.id })));
  }

  /* ================= tab: settings and diagnostics ================= */

  function SettingsTab() {
    var U = getUI();
    var h = U.h, RN = U.RN, c = U.c, st = U.st, React = U.React;
    var tick = React.useState(0);
    var bump = function () { tick[1](function (x) { return x + 1; }); };
    var s = S();
    return h(RN.View, null,
      h(c.Card, { title: "Limits", sub: "Safety caps for spam and purge." },
        h(c.Field, { label: "Spam: max messages per run", value: String(s.spamMaxCount), keyboardType: "numeric", onChange: function (v) { s.spamMaxCount = Math.max(1, Math.min(100, Math.floor(num(v, 30)))); bump(); } }),
        h(c.Field, { label: "Spam: min seconds between messages", value: String(s.spamMinDelay), keyboardType: "numeric", onChange: function (v) { s.spamMinDelay = Math.max(1, num(v, 1.2)); bump(); } }),
        h(c.Field, { label: "Purge: max messages per run", value: String(s.purgeMax), keyboardType: "numeric", onChange: function (v) { s.purgeMax = Math.max(1, Math.min(500, Math.floor(num(v, 100)))); bump(); } })),
      h(c.Card, { title: "Quick bar", sub: "A row of shortcuts above the chat input." },
        h(c.Toggle, { label: "Show quick bar", desc: "EXPERIMENTAL: on some chats it can hide the message box. If you cannot type, turn it off here and reopen the chat.", value: s.quickBar, onChange: function (v) { s.quickBar = v; bump(); } }),
        h(RN.Text, { style: st.desc }, "Hook: " + (diag.quickBar || "not tried"))),
      h(c.Card, { title: "Fake ping" },
        h(c.Toggle, { label: "Also write @everyone and @here", desc: "Shows as a mention but never notifies", value: s.fakePing.everyone, onChange: function (v) { s.fakePing.everyone = v; bump(); } }),
        h(c.Toggle, { label: "Skip bot (managed) roles", value: s.fakePing.skipManaged, onChange: function (v) { s.fakePing.skipManaged = v; bump(); } }),
        h(RN.Text, { style: st.desc }, "Sent with Discord's no-notification mention setting, so nobody gets pinged. Run it with the Fake ping button in the quick bar or /fakeping.")),
      h(c.Card, { title: "General" },
        h(c.Toggle, { label: "Re-apply activity at launch", desc: "Sets your activity again when the app starts", value: s.reapply, onChange: function (v) { s.reapply = v; bump(); } })),
      h(c.Card, { title: "Diagnostics", sub: "Useful if something does not work." },
        h(RN.Text, { style: st.desc }, "Hidden channels: " + diag.hidden),
        h(RN.Text, { style: st.desc }, "Colors: " + (diag.colors || "n/a")),
        h(RN.Text, { style: st.desc }, "Role pill: " + diag.rolePill),
        h(RN.Text, { style: st.desc }, "Reactions sent: " + diag.reactCount),
        h(RN.Text, { style: st.desc }, "Ghost typing: " + (diag.ghost || "not tried")),
        h(RN.Text, { style: st.desc }, "Quick bar: " + (diag.quickBar || "not tried")),
        h(RN.Text, { style: st.desc }, "REST module: " + (restApi() ? "found" : "NOT found")),
        h(RN.Text, { style: st.desc }, "Message sender: " + (msgActions() ? "found" : "NOT found")),
        h(RN.Text, { style: st.desc }, "Last error: " + (diag.lastError || "none")),
        h(c.BtnRow, null,
          h(c.Btn, { label: "Copy diagnostics", onPress: function () {
            copy(["Suite " + VERSION, "hidden: " + diag.hidden, "colors: " + diag.colors, "rolePill: " + diag.rolePill, "reacts: " + diag.reactCount, "rest: " + Boolean(restApi()), "msg: " + Boolean(msgActions()), "lastError: " + diag.lastError].join("\n"));
          } }))));
  }

  /* ================= settings page ================= */

  var TABS = [
    { value: "status", label: "Status" },
    { value: "react", label: "Auto react" },
    { value: "tools", label: "Tools" },
    { value: "chat", label: "Chat" },
    { value: "mentions", label: "Mentions" },
    { value: "servers", label: "Servers" },
    { value: "accounts", label: "Accounts" },
    { value: "settings", label: "Settings" }
  ];

  function SettingsPage() {
    var U = getUI();
    var h = U.h, RN = U.RN, c = U.c, st = U.st, React = U.React;
    var tabS = React.useState("status");
    V.storage.useProxy(storage);
    var body = tabS[0] === "react" ? ReactTab : tabS[0] === "tools" ? ToolsTab : tabS[0] === "servers" ? ServersTab : tabS[0] === "accounts" ? AccountsTab : tabS[0] === "chat" ? ChatTab : tabS[0] === "mentions" ? MentionsTab : tabS[0] === "settings" ? SettingsTab : StatusTab;
    return h(RN.View, { style: { flex: 1 } },
      h(c.Tabs, { items: TABS, value: tabS[0], onChange: tabS[1] }),
      h(RN.ScrollView, { style: { flex: 1 }, contentContainerStyle: st.page, keyboardShouldPersistTaps: "handled" },
        h(body, { key: tabS[0] })));
  }


  /* ================= tab: chat (copy tools, scheduler, typing) ================= */

  function CopyCard() {
    var U = getUI();
    var h = U.h, RN = U.RN, c = U.c, st = U.st, React = U.React;
    var idS = React.useState("");
    var info = userInfo(idS[0]);
    function go(what) {
      var r = copyThing(what, currentChannelId());
      if (r.error) toast(r.error); else copy(r.text);
    }
    return h(c.Card, { title: "Copy tools", sub: "Works on the channel you have open: " + channelLabel(currentChannelId()) },
      h(c.BtnRow, null,
        h(c.Btn, { label: "Last message", onPress: function () { go("text"); } }),
        h(c.Btn, { label: "Message link", onPress: function () { go("link"); } }),
        h(c.Btn, { label: "Message ID", onPress: function () { go("id"); } }),
        h(c.Btn, { label: "Author ID", onPress: function () { go("author"); } }),
        h(c.Btn, { label: "Channel ID", onPress: function () { go("channel"); } }),
        h(c.Btn, { label: "Channel link", onPress: function () { go("channellink"); } }),
        h(c.Btn, { label: "Server ID", onPress: function () { go("server"); } })),
      h(c.Label, { text: "User lookup" }),
      h(c.Field, { value: idS[0], onChange: idS[1], placeholder: "Paste a user ID", keyboardType: "numeric" }),
      info ? h(RN.View, null,
        h(RN.Text, { style: st.text }, info.name),
        h(RN.Text, { style: st.desc }, "Account created: " + dateText(info.created)),
        h(c.BtnRow, null,
          h(c.Btn, { label: "Copy ID", onPress: function () { copy(info.id); } }),
          h(c.Btn, { label: "Copy created date", onPress: function () { copy(dateText(info.created)); } }),
          info.avatar ? h(c.Btn, { label: "Copy avatar link", onPress: function () { copy(info.avatar); } }) : null)) : null);
  }

  function ScheduleCard() {
    var U = getUI();
    var h = U.h, RN = U.RN, c = U.c, st = U.st, React = U.React;
    var tick = React.useState(0);
    var textS = React.useState("");
    var whenS = React.useState("");
    var bump = function () { tick[1](function (x) { return x + 1; }); };
    var list = S().scheduled;
    React.useEffect(function () {
      var iv = setInterval(bump, 2000);
      return function () { clearInterval(iv); };
    }, []);
    var quick = [["+5 min", 5], ["+30 min", 30], ["+1 h", 60], ["+3 h", 180]];

    function schedule(atMs) {
      try {
        addScheduled(currentChannelId(), textS[0], atMs);
        textS[1]("");
        bump();
        toast("Scheduled");
      } catch (e) {
        toast(errText(e));
      }
    }

    return h(c.Card, { title: "Message scheduler", sub: "Sends in the channel you have open now: " + channelLabel(currentChannelId()) + ". The app must be open at that time." },
      h(c.Field, { label: "Message", value: textS[0], onChange: textS[1], multiline: true }),
      h(c.Label, { text: "Send in" }),
      h(c.BtnRow, null, quick.map(function (q) {
        return h(c.Btn, { key: q[0], label: q[0], onPress: function () { schedule(Date.now() + q[1] * 60000); } });
      })),
      h(c.Field, { label: "Or at a time (18:30 or 2026-12-01 09:00)", value: whenS[0], onChange: whenS[1] }),
      h(c.BtnRow, null,
        h(c.Btn, { label: "Schedule", primary: true, onPress: function () {
          var t = parseWhen(whenS[0]);
          if (!isFinite(t)) { toast("Use 18:30 or 2026-12-01 09:00"); return; }
          schedule(t);
        } })),
      list.length ? h(RN.View, { style: { marginTop: 8 } }, list.slice().sort(function (a, b) { return a.at - b.at; }).map(function (x) {
        return h(RN.View, { key: x.id, style: st.listRow },
          h(RN.View, { style: { flex: 1 } },
            h(RN.Text, { style: st.label }, clip(x.text, 60)),
            h(RN.Text, { style: st.desc }, new Date(x.at).toLocaleString() + "  -  " + channelLabel(x.channelId) + "  -  " + (x.status || "waiting"))),
          h(c.Btn, { label: x.status ? "Remove" : "Cancel", style: { marginRight: 0, marginBottom: 0 }, onPress: function () { cancelScheduled(x.id); bump(); } }));
      })) : null);
  }

  function TypingCard() {
    var U = getUI();
    var h = U.h, RN = U.RN, c = U.c, st = U.st, React = U.React;
    var tick = React.useState(0);
    var bump = function () { tick[1](function (x) { return x + 1; }); };
    var s = S();
    var cur = currentChannelId();
    return h(c.Card, { title: "Typing", sub: "Control the 'typing...' indicator others see." },
      h(c.Toggle, { label: "Ghost typing", desc: "Others never see you typing, anywhere", value: s.ghostType, onChange: function (v) { s.ghostType = v; bump(); } }),
      h(RN.Text, { style: st.desc }, "Ghost hook: " + (diag.ghost || "not tried")),
      h(c.Toggle, { label: "Infinite typing", desc: "Shows you as typing nonstop in the channels below, even if you are not typing", value: s.infiniteOn, onChange: function (v) {
        if (v && !s.typingChannels.length) { toast("Add a channel first"); return; }
        setInfinite(v);
        bump();
      } }),
      h(c.Label, { text: "Channels (max 5)" }),
      s.typingChannels.length ? s.typingChannels.map(function (id) {
        return h(RN.View, { key: id, style: st.listRow },
          h(RN.Text, { style: [st.label, { flex: 1 }] }, channelLabel(id) + (guildOfChannel(id) ? "  -  " + (function () { var g = guildById(guildOfChannel(id)); return g ? g.name : ""; })() : "")),
          h(c.Btn, { label: "Remove", style: { marginRight: 0, marginBottom: 0 }, onPress: function () { toggleTypingChannel(id); bump(); } }));
      }) : h(RN.Text, { style: st.desc }, "None yet"),
      h(c.BtnRow, null,
        h(c.Btn, { label: "Add current channel", disabled: !cur || s.typingChannels.indexOf(cur) !== -1, onPress: function () {
          if (!toggleTypingChannel(cur)) toast("Max 5 channels");
          bump();
        } })),
      h(RN.Text, { style: st.desc }, "Discord refreshes the indicator every ~10 s, so this sends a signal every 8 s while the app is open."));
  }

  function ChatTab() {
    var U = getUI();
    return U.h(U.RN.View, null, U.h(ScheduleCard, null), U.h(TypingCard, null), U.h(CopyCard, null));
  }

  /* ================= tab: mentions ================= */

  var KIND_COLOR = { mention: "#5865f2", everyone: "#faa61a", role: "#3ba55d" };

  function MentionsTab() {
    var U = getUI();
    var h = U.h, RN = U.RN, c = U.c, st = U.st, React = U.React;
    var tick = React.useState(0);
    var qS = React.useState("");
    var bump = function () { tick[1](function (x) { return x + 1; }); };
    var ml = S().mentionLog;
    var list = S().mentions;
    var q = qS[0].toLowerCase();
    var shown = list.filter(function (x) {
      return !q || x.content.toLowerCase().indexOf(q) !== -1 || x.author.toLowerCase().indexOf(q) !== -1;
    });
    React.useEffect(function () {
      var iv = setInterval(bump, 3000);
      return function () { clearInterval(iv); };
    }, []);

    function exportAll() {
      copy(list.map(function (x) {
        return "[" + new Date(x.at).toLocaleString() + "] " + x.author + " in " + channelLabel(x.channelId) + ": " + x.content + "\n" + messageLink(x.channelId, x.id);
      }).join("\n\n"));
    }

    return h(RN.View, null,
      h(c.Card, { title: "Mention logger", sub: "Keeps every ping, including from muted servers and channels." },
        h(c.Toggle, { label: "Enabled", value: ml.enabled, onChange: function (v) { ml.enabled = v; bump(); } }),
        h(c.Toggle, { label: "Log @everyone and @here", value: ml.everyone, onChange: function (v) { ml.everyone = v; bump(); } }),
        h(c.Toggle, { label: "Log role pings that include you", value: ml.roles, onChange: function (v) { ml.roles = v; bump(); } }),
        h(RN.Text, { style: st.desc }, "Only pings that arrive while the app is running are logged. Keeps the latest " + ml.max + ".")),
      h(c.Card, { title: "Log (" + list.length + ")" },
        h(c.Field, { value: qS[0], onChange: qS[1], placeholder: "Search author or text" }),
        h(c.BtnRow, null,
          h(c.Btn, { label: "Copy all", onPress: exportAll, disabled: !list.length }),
          h(c.Btn, { label: "Clear", danger: true, disabled: !list.length, onPress: function () {
            confirmThen("Clear the mention log?", "All " + list.length + " entries will be deleted.", "Clear", function () { list.length = 0; bump(); });
          } })),
        shown.length ? shown.slice(0, 150).map(function (x) {
          var g = x.guildId ? guildById(x.guildId) : null;
          return h(RN.TouchableOpacity, { key: x.id, style: [st.listRow, { alignItems: "flex-start" }], onPress: function () { copy(messageLink(x.channelId, x.id)); } },
            h(RN.View, { style: { flex: 1 } },
              h(RN.View, { style: { flexDirection: "row", alignItems: "center", flexWrap: "wrap" } },
                h(RN.Text, { style: st.label }, x.author),
                h(c.Badge, { text: x.kind.toUpperCase(), color: KIND_COLOR[x.kind] })),
              h(RN.Text, { style: st.text }, x.content || "(no text)"),
              h(RN.Text, { style: st.desc }, (g ? g.name + " - " : "") + channelLabel(x.channelId) + " - " + new Date(x.at).toLocaleString() + "  (tap to copy link)")));
        }) : h(RN.Text, { style: st.desc }, list.length ? "No match" : "Nothing logged yet")));
  }

  /* ================= bulk server actions (shown in the Servers tab) ================= */

  function BulkCard() {
    var U = getUI();
    var h = U.h, RN = U.RN, c = U.c, st = U.st, React = U.React;
    var selS = React.useState({});
    var busyS = React.useState("");
    var qS = React.useState("");
    var guilds = guildList();
    var sel = selS[0];
    var ids = guilds.filter(function (g) { return sel[g.id]; }).map(function (g) { return g.id; });
    var shown = guilds.filter(function (g) { return !qS[0] || String(g.name).toLowerCase().indexOf(qS[0].toLowerCase()) !== -1; });

    function toggle(id) {
      var n = {};
      for (var k in sel) n[k] = sel[k];
      if (n[id]) delete n[id]; else n[id] = true;
      selS[1](n);
    }
    function setAll(on) {
      var n = {};
      if (on) shown.forEach(function (g) { n[g.id] = true; });
      selS[1](n);
    }
    function report(label, r) {
      var msg = label + ": " + r.ok.length + " done";
      if (r.failed.length) msg += ", " + r.failed.length + " failed (" + r.failed[0].error + ")";
      if (r.skipped && r.skipped.length) msg += ", " + r.skipped.length + " skipped (you own them)";
      toast(msg);
    }
    function markRead(list) {
      if (!list.length) { toast("Select servers first"); return; }
      busyS[1]("read");
      markGuildsRead(list, function (d, t) { busyS[1]("read " + d + "/" + t); }).then(function (r) { report("Mark as read", r); }).catch(function (e) { toast(errText(e)); }).then(function () { busyS[1](""); });
    }
    function leave() {
      if (!ids.length) { toast("Select servers first"); return; }
      var owned = ids.filter(isOwner).length;
      confirmThen("Leave " + (ids.length - owned) + " server" + (ids.length - owned === 1 ? "" : "s") + "?",
        "You will leave the selected servers and lose access until you are invited again." + (owned ? " " + owned + " you own will be skipped." : ""),
        "Leave", function () {
          busyS[1]("leave");
          leaveGuilds(ids, function (d, t) { busyS[1]("leave " + d + "/" + t); }).then(function (r) {
            report("Leave", r);
            selS[1]({});
          }).catch(function (e) { toast(errText(e)); }).then(function () { busyS[1](""); });
        });
    }

    return h(c.Card, { title: "Bulk server actions", sub: "Tick servers, then mark them read or leave them. " + ids.length + " selected." },
      h(c.Field, { value: qS[0], onChange: qS[1], placeholder: "Search servers" }),
      h(c.BtnRow, null,
        h(c.Btn, { label: "Select all", onPress: function () { setAll(true); } }),
        h(c.Btn, { label: "None", onPress: function () { setAll(false); } })),
      shown.map(function (g) {
        var on = Boolean(sel[g.id]);
        return h(RN.TouchableOpacity, { key: g.id, style: st.listRow, onPress: function () { toggle(g.id); } },
          h(c.Avatar, { name: g.name, uri: guildIconUrl(g) }),
          h(RN.View, { style: { flex: 1 } },
            h(RN.Text, { style: st.label }, g.name),
            isOwner(g.id) ? h(RN.Text, { style: st.desc }, "You own this server") : null),
          h(RN.Switch, { value: on, onValueChange: function () { toggle(g.id); } }));
      }),
      h(c.BtnRow, null,
        h(c.Btn, { label: busyS[0].indexOf("read") === 0 ? "Marking... " + busyS[0].slice(5) : "Mark selected read", primary: true, disabled: Boolean(busyS[0]), onPress: function () { markRead(ids); } }),
        h(c.Btn, { label: "Mark ALL read", disabled: Boolean(busyS[0]), onPress: function () {
          confirmThen("Mark every server as read?", "All " + guilds.length + " servers will show no unread badges.", "Mark all", function () { markRead(guilds.map(function (g) { return g.id; })); });
        } }),
        h(c.Btn, { label: busyS[0].indexOf("leave") === 0 ? "Leaving... " + busyS[0].slice(6) : "Leave selected", danger: true, disabled: Boolean(busyS[0]), onPress: leave })));
  }


  /* ================= quick bar above the chat input ================= */

  function QuickBar(p) {
    var U = getUI();
    var h = U.h, RN = U.RN, st = U.st, React = U.React;
    var tick = React.useState(0);
    var bump = function () { tick[1](function (x) { return x + 1; }); };
    var cid = p.channelId;
    var s = S();
    var typing = s.typingChannels.indexOf(cid) !== -1 && s.infiniteOn;
    var gid = guildOfChannel(cid);

    function chip(label, on, onPress) {
      return h(RN.TouchableOpacity, { key: label, style: [st.chip, on ? st.chipOn : null, { paddingVertical: 5 }], onPress: onPress },
        h(RN.Text, { style: [st.chipText, on ? st.chipTextOn : null] }, label));
    }

    var items = [
      chip("Ghost", s.ghostType, function () { s.ghostType = !s.ghostType; toast("Ghost typing " + (s.ghostType ? "on" : "off")); bump(); }),
      chip("Type forever", typing, function () {
        if (typing) {
          toggleTypingChannel(cid);
          if (!s.typingChannels.length) setInfinite(false);
        } else {
          if (s.typingChannels.indexOf(cid) === -1 && !toggleTypingChannel(cid)) { toast("Max 5 channels"); return; }
          setInfinite(true);
        }
        bump();
      }),
      chip("Hidden", s.showHidden, function () { s.showHidden = !s.showHidden; toast("View all channels " + (s.showHidden ? "on" : "off")); bump(); }),
      chip("Auto react", s.autoReactEnabled, function () { s.autoReactEnabled = !s.autoReactEnabled; toast("Auto react " + (s.autoReactEnabled ? "on" : "off")); bump(); }),
      chip("Copy last", false, function () {
        var r = copyThing("text", cid);
        if (r.error) toast(r.error); else copy(r.text);
      }),
      gid ? chip("Fake ping", false, function () {
        confirmThen("Fake ping all roles?", "Posts mentions of every role here. Nobody is notified.", "Post", function () {
          fakePingAll(cid).then(function (r) { toast("Posted " + r.messages + " message(s)"); }).catch(function (e) { toast("Fake ping: " + errText(e)); });
        });
      }) : null,
      spamState() ? chip("Stop spam", true, function () { stopSpam(); bump(); }) : null
    ].filter(Boolean);

    return h(RN.ScrollView, { horizontal: true, showsHorizontalScrollIndicator: false, keyboardShouldPersistTaps: "always", style: { flexGrow: 0, flexShrink: 0, height: 42, backgroundColor: U.SC.BACKGROUND_TERTIARY }, contentContainerStyle: { paddingHorizontal: 8, paddingVertical: 4, alignItems: "center" } }, items);
  }

  function patchQuickBar() {
    var mods = [];
    try {
      var m = V.metro.findByName("ChatInputGuardWrapper", false);
      if (m && typeof m["default"] === "function") mods.push({ obj: m, key: "default" });
    } catch (e) {}
    if (!mods.length) {
      findAllByProps("ChatInputGuardWrapper").forEach(function (o) { mods.push({ obj: o, key: "ChatInputGuardWrapper" }); });
    }
    diag.quickBar = mods.length ? "hooked, waiting for a chat to open" : "chat input wrapper not found";
    mods.forEach(function (t) {
      try {
        unpatches.push(V.patcher.after(t.key, t.obj, function (args, res) {
          try {
            if (!S().quickBar || !res) return undefined;
            var props0 = args[0];
            var channel = props0 && props0.channel;
            if (!channel || !channel.id) return undefined;
            var U = getUI();
            diag.quickBar = "showing in " + channelLabel(channel.id);
            return U.h(U.RN.View, { style: { flex: 1 } }, U.h(QuickBar, { channelId: channel.id }), U.h(U.RN.View, { style: { flex: 1 } }, res));
          } catch (e) {
            diag.lastError = errText(e);
            return undefined;
          }
        }));
      } catch (e2) {
        diag.quickBar = "could not patch: " + errText(e2);
      }
    });
  }


  /* ================= account switcher (tokens stay on this device) ================= */

  var acctMods = null;

  function acctModules() {
    if (acctMods) return acctMods;
    var M = V.metro, auth = null, actions = null, users = null;
    try { auth = M.findByStoreName && M.findByStoreName("AuthenticationStore"); } catch (e) {}
    if (!auth || typeof auth.getToken !== "function") {
      try { auth = M.findByProps("getToken", "getId"); } catch (e2) {}
    }
    try { actions = M.findByProps("switchAccountToken"); } catch (e3) {}
    try { users = M.findByStoreName && M.findByStoreName("UserStore"); } catch (e4) {}
    acctMods = { auth: auth, actions: actions, users: users };
    return acctMods;
  }

  function acctList() {
    ensureSettings();
    if (!Array.isArray(storage.settings.accounts)) storage.settings.accounts = [];
    return storage.settings.accounts;
  }

  function acctCurrent() {
    var m = acctModules(), u = null, token = null;
    try { u = m.users && m.users.getCurrentUser && m.users.getCurrentUser(); } catch (e) {}
    try { token = m.auth && m.auth.getToken && m.auth.getToken(); } catch (e2) {}
    if (!u || !u.id) return null;
    var avatar = null;
    try {
      if (u.avatar) avatar = "https://cdn.discordapp.com/avatars/" + u.id + "/" + u.avatar + ".png?size=64";
    } catch (e3) {}
    return { id: String(u.id), username: String(u.globalName || u.username || u.id), handle: String(u.username || ""), avatar: avatar, token: typeof token === "string" ? token : null };
  }

  /* keep the stored token of the logged in account fresh (tokens can change) */
  function acctRefresh() {
    var cur = acctCurrent();
    if (!cur || !cur.token) return;
    var list = acctList();
    for (var i = 0; i < list.length; i++) {
      if (list[i].id === cur.id) {
        if (list[i].token !== cur.token) list[i].token = cur.token;
        list[i].username = cur.username;
        if (cur.avatar) list[i].avatar = cur.avatar;
        return;
      }
    }
  }

  function acctSaveCurrent(nick) {
    var cur = acctCurrent();
    if (!cur) throw new Error("Could not read the current account");
    if (!cur.token) throw new Error("Could not read the login token");
    var list = acctList();
    for (var i = 0; i < list.length; i++) {
      if (list[i].id === cur.id) {
        list[i].token = cur.token;
        list[i].username = cur.username;
        list[i].avatar = cur.avatar;
        if (nick) list[i].nick = nick;
        return list[i];
      }
    }
    var entry = { id: cur.id, username: cur.username, avatar: cur.avatar, token: cur.token, nick: nick || "", savedAt: Date.now() };
    list.push(entry);
    return entry;
  }

  function acctRemove(id) {
    var list = acctList();
    for (var i = 0; i < list.length; i++) if (list[i].id === id) { list.splice(i, 1); return true; }
    return false;
  }

  /* true = valid, false = rejected by Discord (expired), null = could not tell (network) */
  function acctCheckToken(token) {
    if (typeof fetch !== "function") return Promise.resolve(null);
    return fetch("https://discord.com/api/v9/users/@me", { method: "GET", headers: { Authorization: token } }).then(function (r) {
      if (r.status === 401 || r.status === 403) return false;
      if (r.status >= 200 && r.status < 300) return true;
      return null;
    }).catch(function () { return null; });
  }

  /* log out locally only (what Discord does while switching): the token stays valid on the server */
  function acctLocalLogout() {
    var D = V.metro.common.FluxDispatcher;
    var cur = acctCurrent();
    if (!D || typeof D.dispatch !== "function") throw new Error("Could not log out locally");
    D.dispatch({ type: "LOGOUT", userId: cur ? cur.id : undefined, isSwitchingAccount: true, goHomeAfterSwitching: true });
  }

  function acctAddAnother() {
    acctSaveCurrent("");
    acctLocalLogout();
  }

  function acctSwitch(entry) {
    var m = acctModules();
    if (!m.actions || typeof m.actions.switchAccountToken !== "function") return Promise.reject(new Error("Discord's switch function was not found in this version"));
    acctRefresh();
    if (!entry || typeof entry.token !== "string" || !entry.token) return Promise.reject(new Error("No saved token for this account"));
    var cur = acctCurrent();
    if (cur && cur.id === entry.id) return Promise.reject(new Error("You are already on this account"));
    return acctCheckToken(entry.token).then(function (ok) {
      if (ok === false) { entry.expired = true; throw new Error("This login expired (it was probably logged out). Log into it again and save it again"); }
      entry.expired = false;
      return m.actions.switchAccountToken(entry.token, true);
    });
  }

  function acctFind(q) {
    var list = acctList(), s = String(q || "").toLowerCase();
    if (!s) return null;
    for (var i = 0; i < list.length; i++) {
      var a = list[i];
      if (a.id === s || String(a.nick || "").toLowerCase() === s || String(a.username || "").toLowerCase() === s) return a;
    }
    for (var j = 0; j < list.length; j++) {
      var b = list[j];
      if (String(b.nick || "").toLowerCase().indexOf(s) === 0 || String(b.username || "").toLowerCase().indexOf(s) === 0) return b;
    }
    return null;
  }

  function AccountsTab() {
    var U = getUI();
    var h = U.h, RN = U.RN, c = U.c, st = U.st, React = U.React;
    var nickS = React.useState("");
    var tickS = React.useState(0);
    var busyS = React.useState("");
    function refresh() { tickS[1](tickS[0] + 1); }
    var mods = acctModules();
    var cur = acctCurrent();
    var list = acctList();
    React.useEffect(function () { try { acctRefresh(); } catch (e) {} }, []);
    var saved = false;
    for (var i = 0; i < list.length; i++) if (cur && list[i].id === cur.id) saved = true;

    function save() {
      try {
        acctSaveCurrent(nickS[0].trim());
        nickS[1]("");
        toast(saved ? "Account updated" : "Account saved");
        refresh();
      } catch (e) { toast(errText(e)); }
    }
    function addAnother() {
      confirmThen("Add another account?", "This saves the current account, then logs out of the app on this phone only (the login stays valid). Sign into the other account on the next screen, then open Accounts and tap Save this account.", "Continue", function () {
        try { acctAddAnother(); } catch (e) { toast(errText(e)); }
      });
    }
    function go(a) {
      confirmThen("Switch to " + (a.nick || a.username) + "?", "Discord will reload into that account.", "Switch", function () {
        busyS[1](a.id);
        acctSwitch(a).catch(function (e) { toast(errText(e)); }).then(function () { busyS[1](""); });
      });
    }
    function del(a) {
      confirmThen("Remove " + (a.nick || a.username) + "?", "This only deletes the saved login from the plugin. The account itself is not touched.", "Remove", function () {
        acctRemove(a.id);
        refresh();
      });
    }

    return h(RN.View, null,
      h(c.Card, { title: "Accounts", sub: "Save your own accounts here and switch in one tap. Logins are stored only in this plugin's storage on your phone and are never shown or sent anywhere." },
        h(RN.View, { style: st.row },
          h(c.Avatar, { name: cur ? cur.username : "?", uri: cur ? cur.avatar : null }),
          h(RN.View, { style: st.rowText },
            h(RN.Text, { style: st.label }, cur ? cur.username : "Not logged in"),
            h(RN.Text, { style: st.desc }, cur ? (saved ? "Saved" : "Not saved yet") : "Could not read the current account"))),
        h(c.Field, { label: "Nickname (optional)", value: nickS[0], onChange: nickS[1], placeholder: "e.g. main, alt" }),
        h(c.BtnRow, null,
          h(c.Btn, { label: saved ? "Update saved login" : "Save this account", primary: true, onPress: save }),
          h(c.Btn, { label: "Add another account", onPress: addAnother })),
        h(RN.Text, { style: st.desc }, "Do not use Discord's normal Log out for an account you want to keep: that cancels its login. Use Add another account instead.")),
      h(c.Card, { title: "Saved accounts", sub: list.length ? "Tap Switch to log into one. To add another account, log into it normally, then come back and save it." : "Nothing saved yet." },
        list.map(function (a) {
          var isCur = cur && cur.id === a.id;
          return h(RN.View, { key: a.id, style: st.listRow },
            h(c.Avatar, { name: a.nick || a.username, uri: a.avatar }),
            h(RN.View, { style: { flex: 1 } },
              h(RN.Text, { style: st.label }, a.nick || a.username),
              h(RN.Text, { style: st.desc }, (a.nick ? a.username + " - " : "") + (isCur ? "current" : a.expired ? "EXPIRED - log in again and re-save" : "saved " + new Date(a.savedAt || 0).toLocaleDateString()))),
            isCur ? null : h(c.Btn, { label: busyS[0] === a.id ? "..." : "Switch", primary: true, onPress: function () { go(a); }, style: { marginRight: 6, marginBottom: 0 } }),
            h(c.Btn, { label: "X", danger: true, onPress: function () { del(a); }, style: { marginRight: 0, marginBottom: 0 } }));
        })),
      !mods.actions ? h(c.Card, { title: "Heads up" }, h(RN.Text, { style: st.desc }, "Discord's account-switch function was not found, so Switch will not work on this version.")) : null);
  }


  /* ================= lifecycle ================= */

  var msgHandler = function (p) { onMessageCreate(p); logMention(p); };

  function installRoleSheet() {
    openRoleSheet = function (gid, rid) {
      try {
        var AS = props("openLazy", "hideActionSheet");
        if (!AS || typeof AS.openLazy !== "function") { toast("Action sheet module not found"); return; }
        var U = getUI();
        var h = U.h, RN = U.RN, SC = U.SC;
        var Sheet = function (sp) {
          return h(RN.View, { style: { backgroundColor: SC.BACKGROUND_SECONDARY, borderTopLeftRadius: 16, borderTopRightRadius: 16 } },
            h(RoleMembersSheet, { gid: sp.gid, rid: sp.rid }));
        };
        AS.openLazy(Promise.resolve({ "default": Sheet }), "SuiteRoleMembers", { gid: gid, rid: rid });
      } catch (e) {
        diag.lastError = errText(e);
        toast("Could not open the list: " + errText(e));
      }
    };
  }

  function reapplyOnLaunch() {
    var s = S();
    if (!s.reapply || !s.activity.enabled) return;
    var tries = 0;
    function attempt() {
      if (!running) return;
      tries++;
      applyActivity().catch(function (e) {
        diag.lastError = "activity: " + errText(e);
        if (tries < 3) sleep(4000).then(attempt);
      });
    }
    sleep(5000).then(attempt);
  }

  function onLoad() {
    running = true;
    ensureSettings();
    try { registerCommands(); } catch (e) { diag.lastError = errText(e); }
    try { patchHidden(); } catch (e2) { diag.hidden = "error: " + errText(e2); }
    try { patchRolePills(); } catch (e3) { diag.rolePill = "error: " + errText(e3); }
    try { installRoleSheet(); } catch (e4) { diag.lastError = errText(e4); }
    try { dispatcher().subscribe("MESSAGE_CREATE", msgHandler); } catch (e5) { diag.lastError = errText(e5); }
    try { patchTyping(); } catch (e6) { diag.ghost = "error: " + errText(e6); }
    try { startScheduler(); } catch (e7) { diag.lastError = errText(e7); }
    try { if (S().infiniteOn) sleep(3000).then(startTypingLoop); } catch (e8) {}
    try { patchQuickBar(); } catch (e9) { diag.quickBar = "error: " + errText(e9); }
    reapplyOnLaunch();
    log("loaded " + VERSION);
  }

  function onUnload() {
    running = false;
    try { dispatcher().unsubscribe("MESSAGE_CREATE", msgHandler); } catch (e) {}
    stopSpam();
    stopPurge();
    stopScheduler();
    stopTypingLoop();
    unpatches.forEach(function (u) { try { u(); } catch (e2) {} });
    unpatches.length = 0;
    commandDisposers.forEach(function (u) { try { u(); } catch (e3) {} });
    commandDisposers.length = 0;
    timers.forEach(function (t) { try { clearTimeout(t); } catch (e4) {} });
    timers.length = 0;
    try { if (S().activity && S().activity.enabled) pushActivity(null); } catch (e5) {}
    log("unloaded");
  }

  return {
    onLoad: onLoad,
    onUnload: onUnload,
    settings: SettingsPage,
    _t: {
      calcEval: calcEval, formatNumber: formatNumber, convertUnits: convertUnits, parseConversion: parseConversion,
      translateText: translateText, langCode: langCode, toBits: toBits, permList: permList, effectivePerms: effectivePerms,
      orderedChannels: orderedChannels, canView: canView, membersWithRole: membersWithRole, buildActivity: buildActivity,
      parseEmojis: parseEmojis, ruleMatches: ruleMatches, onMessageCreate: onMessageCreate, startSpam: startSpam,
      purgeOwn: purgeOwn, stopSpam: stopSpam, expiryIso: expiryIso, applyStatus: applyStatus, applyActivity: applyActivity,
      SettingsPage: SettingsPage, RoleMembersSheet: RoleMembersSheet, diag: diag, ensureSettings: ensureSettings,
      isViewChannelArg: isViewChannelArg, refreshChannelList: refreshChannelList, patchHidden: patchHidden, patchRolePills: patchRolePills,
      copyThing: copyThing, userInfo: userInfo, snowflakeDate: snowflakeDate, addScheduled: addScheduled, cancelScheduled: cancelScheduled,
      checkScheduled: checkScheduled, parseWhen: parseWhen, setInfinite: setInfinite, toggleTypingChannel: toggleTypingChannel, logMention: logMention,
      markGuildsRead: markGuildsRead, leaveGuilds: leaveGuilds, patchTyping: patchTyping, sendTyping: sendTyping, typingTick: typingTick,
      fakePingAll: fakePingAll, fakePingChunks: fakePingChunks, patchQuickBar: patchQuickBar, QuickBar: QuickBar,
      openRoleSheet: function (g, r) { return openRoleSheet(g, r); }, installRoleSheet: installRoleSheet
    }
  };
})();
  })(sub("su:"));

  function safe(label, part, fn) {
    try {
      if (part && typeof part[fn] === "function") part[fn]();
    } catch (e) {
      loadErrors[label] = String(e && e.message ? e.message : e);
      try { base.logger.log("[Combined] " + label + " " + fn + " failed: " + loadErrors[label]); } catch (e2) {}
    }
  }

  var Boundary = null;
  function getBoundary() {
    if (Boundary) return Boundary;
    var React = base.metro.common.React;
    Boundary = function (props) {
      React.Component.call(this, props);
      this.state = { err: null };
    };
    Boundary.prototype = Object.create(React.Component.prototype);
    Boundary.prototype.constructor = Boundary;
    Boundary.getDerivedStateFromError = function (e) { return { err: String(e && e.message ? e.message : e) }; };
    Boundary.prototype.render = function () {
      if (this.state.err) {
        return React.createElement(base.metro.common.ReactNative.Text, { style: { color: "#ed4245", padding: 16, fontSize: 13 } }, "This page crashed: " + this.state.err);
      }
      return this.props.children;
    };
    return Boundary;
  }

  function CombinedSettings() {
    var React = base.metro.common.React;
    var RN = base.metro.common.ReactNative;
    var h = React.createElement;
    var SC = (base.ui && base.ui.semanticColors) || {};
    var tabS = React.useState("suite");
    var tab = tabS[0];
    var bg = SC.BACKGROUND_SECONDARY !== undefined ? SC.BACKGROUND_SECONDARY : "#2b2d31";
    var txt = SC.TEXT_NORMAL !== undefined ? SC.TEXT_NORMAL : "#dbdee1";
    var muted = SC.TEXT_MUTED !== undefined ? SC.TEXT_MUTED : "#949ba4";
    function pill(value, label) {
      var on = tab === value;
      return h(RN.TouchableOpacity, { key: value, onPress: function () { tabS[1](value); }, style: { flex: 1, paddingVertical: 10, borderRadius: 10, alignItems: "center", marginHorizontal: 4, backgroundColor: on ? "#5865f2" : bg } },
        h(RN.Text, { style: { color: on ? "#ffffff" : txt, fontSize: 15, fontWeight: "800" } }, label));
    }
    var part = tab === "logger" ? LOGGER : SUITE;
    var err = loadErrors[tab];
    var Body = part && part.settings;
    var B = getBoundary();
    return h(RN.View, { style: { flex: 1 } },
      h(RN.View, { style: { flexDirection: "row", paddingHorizontal: 8, paddingTop: 10 } }, pill("suite", "Suite"), pill("logger", "Message Logger")),
      err ? h(RN.Text, { style: { color: "#ed4245", fontSize: 13, padding: 14 } }, (tab === "logger" ? "Message Logger" : "Suite") + " failed to start, so its page is hidden: " + err) :
        (Body ? h(RN.View, { style: { flex: 1 }, key: tab }, h(B, null, h(Body, null))) : h(RN.Text, { style: { color: muted, padding: 16 } }, "Nothing to show")));
  }

  return {
    onLoad: function () {
      safe("logger", LOGGER, "onLoad");
      safe("suite", SUITE, "onLoad");
    },
    onUnload: function () {
      safe("logger", LOGGER, "onUnload");
      safe("suite", SUITE, "onUnload");
    },
    settings: CombinedSettings,
    _t: { logger: LOGGER, suite: SUITE, errors: loadErrors }
  };
})()
