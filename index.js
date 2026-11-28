(function () {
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
})()
