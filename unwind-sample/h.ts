// Small executor for the unwinding rule only, on the repository's adapter, unmodified. No journal, one durable result per turn, oldest first.
const REPO = import.meta.dir + "/..";
const { makeAdapter } = await import(process.env.COPY ? import.meta.dir + "/adapter-copy/Runtime.ts" : REPO + "/src/adapter/Runtime.ts");
const E = REPO + "/node_modules/effect/dist/";
export const M: any = await import(E + "index.js"); const { Effect, Metric } = M;
export const { getCurrentFiber } = await import(E + "internal/effect.js");
export const Key: any = Metric.FiberRuntimeMetrics;
// link: "probe" = the author's probe (record kept by task, or pending); "exact" = record tied to the constructed fiber by its number.
// judge: "snapshot" = protection judged once for the round; "each" = judged per fiber just before it would be interrupted. rule: "creator" | "owner" (plain: interrupt only fibers without a creator but the root = the owners named) | "none"
// later: "turnEnd" (the text) | "noStarts" (look again whenever no queued task starts a fiber). dead: "dead" (the text) | "inherit" (a fiber whose creator ended takes the creator's creator)
// exitRule: a fiber constructed while a fiber's exit is being reported takes that fiber's creator
export const go = (program: (x: any) => any, o: any = {}) => {
  const link = o.link ?? "exact", judge = o.judge ?? "snapshot", later = o.later ?? "turnEnd";
  const log: string[] = [], q: number[] = [], starts = new Map<number, any>(), creator = new Map<any, any>(), ids = new Map<any, number>(), byNum = new Map<number, any>(), asked = new Set<any>(), ops: any[] = [];
  let slice = false, pending: any = null, task: any = null, unknown = 0, rootExit: any = null, stranger = 0, exiting: any = null, inHook = false; const names = new Map<any, string>();
  const hook = { recordFiberStart: () => { if (inHook) return; inHook = true; const n = Effect.runFork(Effect.void).id - 1; inHook = false; let by = getCurrentFiber();
      if (o.exitRule && exiting && exiting.cur === by) by = creator.get(exiting.f); byNum.set(n, { by }); pending = { by }; }, recordFiberEnd: () => {} };
  const host: any = { emit: (e: any) => { if (e._tag === "Queue") { q.push(e.task); if (pending) { starts.set(e.task, pending); pending = null; } } if (e._tag === "RootExit") { rootExit = e.exit; } },
    clock: () => 0, draw: () => 0, inSlice: () => slice, foreign: (k: string) => log.push("FOREIGN " + k), noteGlobal() {}, step: () => { exiting = null; },
    register: (id: number) => { const f = getCurrentFiber(); ids.set(f, id); const c = link === "probe" ? (pending ?? task) : byNum.get(f.id); pending = null; if (link === "probe") task = null; exiting = null;
      if (ids.size > 1) { if (!c || !c.by) { unknown++; log.push("UNKNOWN creator of fiber " + id); } creator.set(f, c?.by); } f.addObserver(() => { exiting = { f, cur: getCurrentFiber() }; }); return false; } };
  const x = { op: (n: string, v?: any) => Effect.callback((resume: any) => { const r = { n, resume, open: true, f: getCurrentFiber() }; ops.push(r); log.push("issue " + n); return Effect.sync(() => { if (r.open) { r.open = false; log.push("CUT " + n); } }); }),
    log: (s: string) => Effect.sync(() => log.push(s)), name: (n: string, e: any) => Effect.suspend(() => { names.set(getCurrentFiber(), n); return e; }) };
  const nm = (f: any) => names.get(f) ?? "#" + ids.get(f);
  const live = () => [...ids.keys()].filter((f) => !f._exit).sort((a, b) => ids.get(a)! - ids.get(b)!);
  const up = (f: any) => { let c = creator.get(f); if (o.dead === "inherit") while (c && c._exit) c = creator.get(c); return c; };
  const prot = (f: any): boolean => { const c = up(f); return !!c && !c._exit && (!c.interruptible || prot(c)); };
  let topDone = false; const cancelRoot = () => a.runTask({ _tag: "RequestInterrupt", fiber: 0 });
  const look = () => { const hit = (f: any) => { asked.add(f); log.push("interrupt " + nm(f)); a.runTask({ _tag: "RequestInterrupt", fiber: ids.get(f) }); };
    if (o.rule === "all") { live().filter((f) => !asked.has(f)).forEach((f) => f._exit || hit(f)); return; }
    if (o.rule === "orphan") { for (const f of live()) { const c = up(f); if (!f._exit && !asked.has(f) && ids.get(f) !== 0 && (!c || c._exit)) hit(f); } return; }
    if (o.rule === "top") { if (!topDone) { topDone = true; for (const f of live()) if (creator.get(f) && ids.get(creator.get(f)) === 0) hit(f); } else for (const f of live()) if (!asked.has(f) && !live().some((g) => asked.has(g))) hit(f); return; }
    if (o.rule === "owner") { for (const f of live()) if (!asked.has(f) && o.owners.includes(nm(f))) hit(f); return; }
    const l = live().filter((f) => !asked.has(f)); if (judge === "snapshot") l.filter((f) => !prot(f)).forEach((f) => f._exit || hit(f)); else l.forEach((f) => { if (!f._exit && !prot(f)) hit(f); }); };
  let first = false, stuck = "";
  const drain = () => { let n = 0; while (q.length) { if (rootExit && !first && !q.some((t) => starts.has(t))) { first = true; log.push("-- first look"); look(); if (!q.length) break; }
      else if (first && later === "noStarts" && !q.some((t) => starts.has(t))) look();
      if (!q.length) break; if (++n > (o.cap ?? 3000)) { stuck = first ? "TURN NEVER ENDS after the first look" : rootExit ? "FIRST LOOK NEVER COMES" : "turn never ends before the exit"; q.length = 0; return; }
      const t = q.shift()!; task = starts.get(t) ?? null; starts.delete(t); a.runTask({ _tag: "RunQueued", task: t }); task = null; pending = null; exiting = null; }
    if (rootExit) { if (!first) { first = true; log.push("-- first look"); } look(); if (q.length) drain(); } };
  const a: any = makeAdapter(Effect.provideService(program(x), Key, hook), 0, host); slice = true; a.runTask({ _tag: "StartRoot" }); pending = null; drain();
  let turns = 0, end = "";
  while (!stuck) { const r = ops.find((r) => r.open && !(o.hold?.includes(r.n))); if (rootExit && !live().length) { end = "OUTPUT"; break; } if (!r) { end = ops.some((r) => r.open) ? "waits" : "BLOCKED (S6 violation)"; break; } if (++turns > 60) { end = "still running after 60 turns"; break; }
    r.open = false; log.push("done " + r.n); r.resume(Effect.succeed(1)); exiting = null; pending = null; drain(); }
  slice = false; return { end: stuck || end, unknown, log, root: rootExit?._tag };
};
export const show = (title: string, r: any, long = true) => console.log(`${title}\n   => ${r.end}; root ${r.root}; unknown creators ${r.unknown}${long ? "\n   " + r.log.join(" | ").slice(0, 1100) : ""}`);
