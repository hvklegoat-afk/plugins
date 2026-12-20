(function () {
  "use strict";

  /* Quest Completer (Revenge / Vendetta format).
     Loaded as: vendetta => { return <this file> }  so it must stay ONE expression.
     Port of the console script: auto-enroll + progress for video, activity and (when the
     platform supports it) game / stream quests. Game and stream quests need the desktop
     client, so on mobile they are listed and skipped. */

  var V = vendetta;
  var storage = V.plugin.storage;
  if (storage.videoSpeed == null) storage.videoSpeed = 5;
  if (storage.requestDelay == null) storage.requestDelay = 1500;
  if (storage.autoStart == null) storage.autoStart = false;
  if (storage.maxEnroll == null) storage.maxEnroll = 3;
  if (storage.maxQuests == null) storage.maxQuests = 4;

  var MAX_TASK_TIME = 25 * 60 * 1000;
  var running = false;
  var runId = 0;
  var tasks = {};
  var doneIds = {};
  var logs = [];
  var listeners = [];

  function emit() {
    for (var i = 0; i < listeners.length; i++) { try { listeners[i](); } catch (e) {} }
  }

  function log(msg, type) {
    var d = new Date();
    var ts = ("0" + d.getHours()).slice(-2) + ":" + ("0" + d.getMinutes()).slice(-2) + ":" + ("0" + d.getSeconds()).slice(-2);
    logs.push({ ts: ts, msg: String(msg), type: type || "info" });
    if (logs.length > 60) logs.shift();
    try { V.logger.log("[QuestCompleter] " + msg); } catch (e) {}
    emit();
  }

  function toast(msg) {
    try { V.ui.toasts.showToast(msg); } catch (e) {}
  }

  var sleep = function (ms) { return new Promise(function (r) { setTimeout(r, ms); }); };
  /* sleep that ends early when the run is stopped */
  async function wait(ms) {
    var id = runId, end = Date.now() + ms;
    while (Date.now() < end && running && id === runId) await sleep(Math.min(500, end - Date.now()));
  }
  var rnd = function (a, b) { return Math.floor(Math.random() * (b - a + 1)) + a; };

  function store(name) {
    try { return V.metro.findByStoreName(name) || null; } catch (e) { return null; }
  }
  function props() {
    try { return V.metro.findByProps.apply(null, arguments) || null; } catch (e) { return null; }
  }

  var cache = {};
  function mod(key, fn) {
    if (!cache[key]) { try { cache[key] = fn() || null; } catch (e) { cache[key] = null; } }
    return cache[key];
  }
  var QuestStore = function () { return mod("quest", function () { return store("QuestStore") || store("QuestsStore") || props("getQuest", "quests"); }); };
  var Rest = function () { return mod("rest", function () { return props("getAPIBaseURL", "get"); }); };
  var Dispatcher = function () { return V.metro.common.FluxDispatcher; };

  /* ---- REST queue with rate-limit handling ---- */

  var queue = [];
  var processing = false;

  function post(url, body) {
    return new Promise(function (resolve, reject) {
      if (!running) return reject("stopped");
      queue.push({ url: url, body: body, resolve: resolve, reject: reject });
      pump();
    });
  }

  async function pump() {
    if (processing) return;
    processing = true;
    while (queue.length) {
      if (!running) {
        var dead = queue; queue = [];
        dead.forEach(function (r) { r.reject("stopped"); });
        break;
      }
      var req = queue.shift();
      try {
        var R = Rest();
        if (!R) throw new Error("Discord REST module not found");
        req.resolve(await R.post({ url: req.url, body: req.body }));
      } catch (e) {
        if (e && e.status === 429) {
          var delay = ((e.body && e.body.retry_after) || 5) * 1000;
          if (delay > 60000) {
            log("Discord rate limit: " + Math.ceil(delay / 60000) + " min. Stopped to avoid more strikes; retry later.", "err");
            req.reject("ratelimited");
            running = false; runId++; emit();
            continue;
          }
          log("Rate limit, pause " + (delay / 1000).toFixed(1) + "s", "warn");
          queue.unshift(req);
          await wait(delay + 1000);
        } else {
          req.reject(e);
        }
      }
      await wait(Number(storage.requestDelay) || 1500);
    }
    processing = false;
  }

  /* ---- task state ---- */

  function setTask(id, data) {
    tasks[id] = data;
    emit();
  }
  function dropTask(id) {
    setTimeout(function () { delete tasks[id]; emit(); }, 2500);
  }

  function finish(q, t) {
    doneIds[q.id] = 1;
    setTask(q.id, { name: t.name, type: t.type, cur: t.target, max: t.target, status: "DONE" });
    log("Completed: " + t.name, "success");
    toast("Quest done: " + t.name);
    dropTask(q.id);
  }

  /* ---- runners ---- */

  async function runVideo(q, t, cfgKey, userStatus, myRun) {
    var cur = (userStatus && userStatus.progress && userStatus.progress[cfgKey] && userStatus.progress[cfgKey].value) || 0;
    setTask(q.id, { name: t.name, type: "VIDEO", cur: cur, max: t.target, status: "RUNNING" });
    var start = Date.now();
    var speed = Number(storage.videoSpeed) || 5;
    while (cur < t.target && running && myRun === runId) {
      cur = Math.min(t.target, cur + speed);
      try {
        var r = await post("/quests/" + q.id + "/video-progress", { timestamp: cur });
        if (r && r.body && r.body.completed_at) { cur = t.target; }
      } catch (e) { if (e === "stopped") return; }
      setTask(q.id, { name: t.name, type: "VIDEO", cur: cur, max: t.target, status: "RUNNING" });
      if (Date.now() - start > MAX_TASK_TIME) { log("Timeout video " + t.name, "err"); return; }
      await sleep(1000);
    }
    if (running && myRun === runId && cur >= t.target) finish(q, t);
  }

  function pickChannel() {
    var sort = store("PrivateChannelSortStore");
    var id = null;
    try { var l = sort && sort.getSortedChannels && sort.getSortedChannels(); if (l && l[0]) id = l[0].id || l[0]; } catch (e) {}
    if (id) return id;
    var ch = store("ChannelStore");
    try {
      var m = ch && ch.getMutablePrivateChannels && ch.getMutablePrivateChannels();
      var k = m && Object.keys(m)[0];
      if (k) return k;
    } catch (e) {}
    try { var s = ch && ch.getSortedPrivateChannels && ch.getSortedPrivateChannels(); if (s && s[0]) return s[0].id; } catch (e) {}
    return null;
  }

  async function runActivity(q, t, myRun) {
    var chan = pickChannel();
    if (!chan) { log("No channel found for " + t.name, "err"); return; }
    var key = "call:" + chan + ":" + rnd(1000, 9999);
    var cur = 0;
    setTask(q.id, { name: t.name, type: "ACTIVITY", cur: cur, max: t.target, status: "RUNNING" });
    var start = Date.now();
    while (cur < t.target && running && myRun === runId) {
      try {
        var r = await post("/quests/" + q.id + "/heartbeat", { stream_key: key, terminal: false });
        var p = r && r.body && r.body.progress && r.body.progress.PLAY_ACTIVITY;
        cur = p && p.value != null ? p.value : cur + 20;
        setTask(q.id, { name: t.name, type: "ACTIVITY", cur: cur, max: t.target, status: "RUNNING" });
        if (cur >= t.target) {
          await post("/quests/" + q.id + "/heartbeat", { stream_key: key, terminal: true });
          break;
        }
      } catch (e) { if (e === "stopped") return; }
      if (Date.now() - start > MAX_TASK_TIME) { log("Timeout activity " + t.name, "err"); return; }
      await sleep(20000);
    }
    if (running && myRun === runId && cur >= t.target) finish(q, t);
  }

  /* ---- main loop ---- */

  function questList() {
    var s = QuestStore();
    if (!s || !s.quests) return [];
    return s.quests instanceof Map ? Array.from(s.quests.values()) : Object.keys(s.quests).map(function (k) { return s.quests[k]; });
  }

  function isOpen(q) {
    var exp = q && q.config && q.config.expiresAt;
    return q && !doneIds[q.id] && !(q.userStatus && q.userStatus.completedAt) && new Date(exp || 0).getTime() > Date.now();
  }

  function classify(q) {
    var cfg = q.config && (q.config.taskConfig || q.config.taskConfigV2);
    if (!cfg || !cfg.tasks) return null;
    var keys = Object.keys(cfg.tasks);
    var find = function (s) { for (var i = 0; i < keys.length; i++) if (keys[i].indexOf(s) !== -1) return keys[i]; return null; };
    var key, type;
    if ((key = find("PLAY"))) type = key === "PLAY_ACTIVITY" ? "ACTIVITY" : "GAME";
    else if ((key = find("STREAM"))) type = "STREAM";
    else if ((key = find("VIDEO"))) type = "VIDEO";
    else if ((key = find("ACTIVITY"))) type = "ACTIVITY";
    else return null;
    return {
      id: q.id,
      name: (q.config.messages && q.config.messages.questName) || (q.config.application && q.config.application.name) || "Quest",
      target: (cfg.tasks[key] && cfg.tasks[key].target) || 0,
      type: type,
      key: key
    };
  }

  var enrolledNow_ = {};
  async function mainLoop(myRun) {
    log("QuestStore: " + (QuestStore() ? "ok" : "MISSING") + " | REST: " + (Rest() ? "ok" : "MISSING"), QuestStore() && Rest() ? "info" : "err");
    if (!QuestStore() || !Rest()) { log("Core modules not found", "err"); running = false; emit(); return; }
    try {
      var qa = props("fetchCurrentQuests");
      if (qa && qa.fetchCurrentQuests) { await qa.fetchCurrentQuests(); await sleep(1500); log("Quests refreshed from Discord", "info"); }
    } catch (e) { log("Refresh failed: " + ((e && e.message) || e), "warn"); }
    log(questList().length + " quest(s) in store, " + questList().filter(isOpen).length + " open", "info");
    var cycle = 1;
    while (running && myRun === runId) {
      log("Cycle #" + cycle, "info");
      var open = questList().filter(isOpen);
      var runnable = function (q) { var c = classify(q); return c && (c.type === "VIDEO" || c.type === "ACTIVITY"); };
      var hasEnrolled = open.some(function (q) { return runnable(q) && ((q.userStatus && q.userStatus.enrolledAt) || enrolledNow_[q.id]); });
      /* one at a time: only enroll a new quest when none is waiting to run */
      var toEnroll = hasEnrolled ? [] : open.filter(function (q) { return runnable(q) && !(q.userStatus && q.userStatus.enrolledAt); }).slice(0, 1);
      if (toEnroll.length) {
        log("Enrolling in " + toEnroll.length + " quest(s)", "warn");
        for (var i = 0; i < toEnroll.length && running; i++) {
          try { await post("/quests/" + toEnroll[i].id + "/enroll", { location: 1 }); enrolledNow_[toEnroll[i].id] = 1; } catch (e) { if (e === "stopped" || e === "ratelimited") break; }
        }
        await wait(1500);
      }
      if (!running || myRun !== runId) break;
      var active = questList().filter(isOpen);
      if (!active.length) { log("No open quest (open the Quests page in Discord once, then Start again)", "warn"); break; }

      var jobs = [];
      var enrolledNow = enrolledNow_;
      active.forEach(function (q) {
        var t = classify(q);
        if (!t) { log("Unknown task type for " + q.id, "warn"); return; }
        if (t.type === "GAME" || t.type === "STREAM") {
          setTask(q.id, { name: t.name, type: t.type, cur: 0, max: t.target, status: "DESKTOP ONLY" });
          return;
        }
        if (!(q.userStatus && q.userStatus.enrolledAt) && !enrolledNow[q.id]) return;
        if (jobs.length >= 1) return;
        setTask(q.id, { name: t.name, type: t.type, cur: 0, max: t.target, status: "QUEUE" });
        jobs.push(function () {
          return t.type === "VIDEO" ? runVideo(q, t, t.key, q.userStatus, myRun) : runActivity(q, t, myRun);
        });
      });

      if (!jobs.length) { log("Nothing runnable on this device", "warn"); break; }
      log("Processing " + jobs.length + " quest(s)", "info");
      /* strictly one quest at a time */
      var idx = 0;
      var workers = [0].map(async function () {
        while (running && myRun === runId && idx < jobs.length) {
          var job = jobs[idx++];
          try { await job(); } catch (e) {}
          await sleep(500);
        }
      });
      await Promise.all(workers);
      if (!running || myRun !== runId) break;
      log("Cycle #" + cycle + " complete, rescanning", "success");
      await sleep(3000);
      cycle++;
    }
    if (myRun === runId) { running = false; emit(); }
  }

  function start() {
    if (running) return;
    running = true;
    runId++;
    enrolledNow_ = {};
    log("Started", "info");
    emit();
    mainLoop(runId).catch(function (e) { log(String((e && e.message) || e), "err"); running = false; emit(); });
  }

  function stop() {
    if (!running) return;
    running = false;
    runId++;
    log("Stopped", "warn");
    emit();
  }

  /* ---- settings page ---- */

  function Settings() {
    var React = V.metro.common.React;
    var RN = V.metro.common.ReactNative;
    var h = React.createElement;
    var force = React.useState(0)[1];
    React.useEffect(function () {
      var f = function () { force(function (n) { return n + 1; }); };
      listeners.push(f);
      return function () { var i = listeners.indexOf(f); if (i !== -1) listeners.splice(i, 1); };
    }, []);
    V.storage.useProxy(storage);

    var SC = (V.ui && V.ui.semanticColors) || {};
    var txt = "#f2f3f5", muted = "#949ba4", card = "#1e1f22";
    var list = Object.keys(tasks).map(function (k) { return tasks[k]; });

    function btn(label, color, onPress) {
      return h(RN.TouchableOpacity, { onPress: onPress, style: { flex: 1, marginHorizontal: 4, paddingVertical: 12, borderRadius: 10, alignItems: "center", backgroundColor: color } },
        h(RN.Text, { style: { color: "#fff", fontWeight: "800", fontSize: 15 } }, label));
    }
    function step(label, key, min, max, delta) {
      var v = Number(storage[key]);
      return h(RN.View, { style: { flexDirection: "row", alignItems: "center", justifyContent: "space-between", padding: 12, backgroundColor: card, borderRadius: 10, marginTop: 8 } },
        h(RN.Text, { style: { color: txt, fontSize: 14 } }, label + ": " + v),
        h(RN.View, { style: { flexDirection: "row" } },
          h(RN.TouchableOpacity, { onPress: function () { storage[key] = Math.max(min, v - delta); }, style: { padding: 8, backgroundColor: "#2b2d31", borderRadius: 8, marginRight: 8 } }, h(RN.Text, { style: { color: txt, fontWeight: "800" } }, "  -  ")),
          h(RN.TouchableOpacity, { onPress: function () { storage[key] = Math.min(max, v + delta); }, style: { padding: 8, backgroundColor: "#2b2d31", borderRadius: 8 } }, h(RN.Text, { style: { color: txt, fontWeight: "800" } }, "  +  "))));
    }

    return h(RN.ScrollView, { style: { flex: 1 }, contentContainerStyle: { padding: 14, paddingBottom: 40 } },
      h(RN.View, { style: { flexDirection: "row" } },
        btn(running ? "Running..." : "Start", running ? "#4e5058" : "#3ba55c", start),
        btn("Stop", "#f04747", stop)),
      step("Video speed (s per tick)", "videoSpeed", 1, 15, 1),
      step("Request delay (ms)", "requestDelay", 500, 5000, 250),
      h(RN.TouchableOpacity, { onPress: function () { storage.autoStart = !storage.autoStart; }, style: { padding: 12, backgroundColor: card, borderRadius: 10, marginTop: 8 } },
        h(RN.Text, { style: { color: txt, fontSize: 14 } }, "Auto start on load: " + (storage.autoStart ? "ON" : "OFF"))),
      h(RN.Text, { style: { color: muted, fontSize: 12, marginTop: 14, marginBottom: 6, fontWeight: "700" } }, "QUESTS"),
      list.length ? list.map(function (t, i) {
        var pct = t.max ? Math.min(100, (t.cur / t.max) * 100) : 0;
        return h(RN.View, { key: i, style: { backgroundColor: card, borderRadius: 10, padding: 12, marginBottom: 8, borderLeftWidth: 4, borderLeftColor: t.status === "DONE" ? "#3ba55c" : "#5865f2" } },
          h(RN.View, { style: { flexDirection: "row", justifyContent: "space-between" } },
            h(RN.Text, { style: { color: txt, fontWeight: "700", flex: 1 }, numberOfLines: 1 }, t.name),
            h(RN.Text, { style: { color: muted, fontSize: 11, fontWeight: "700" } }, t.status)),
          h(RN.Text, { style: { color: muted, fontSize: 11, marginVertical: 4 } }, Math.floor(t.cur) + " / " + t.max + "s"),
          h(RN.View, { style: { height: 6, backgroundColor: "#2b2d31", borderRadius: 3, overflow: "hidden" } },
            h(RN.View, { style: { height: 6, width: pct + "%", backgroundColor: t.status === "DONE" ? "#3ba55c" : "#5865f2" } })));
      }) : h(RN.Text, { style: { color: muted, fontSize: 13 } }, "No active quest."),
      h(RN.Text, { style: { color: muted, fontSize: 12, marginTop: 14, marginBottom: 6, fontWeight: "700" } }, "LOG"),
      h(RN.View, { style: { backgroundColor: "#0e0f10", borderRadius: 10, padding: 10 } },
        logs.length ? logs.slice(-30).map(function (l, i) {
          var c = l.type === "err" ? "#f04747" : l.type === "warn" ? "#faa61a" : l.type === "success" ? "#3ba55c" : "#949ba4";
          return h(RN.Text, { key: i, style: { color: c, fontSize: 11, marginBottom: 3 } }, l.ts + "  " + l.msg);
        }) : h(RN.Text, { style: { color: muted, fontSize: 11 } }, "Empty")));
  }

  return {
    onLoad: function () {
      if (storage.autoStart) setTimeout(start, 4000);
    },
    onUnload: function () {
      running = false;
      runId++;
      queue = [];
      listeners = [];
    },
    settings: Settings
  };
})()
