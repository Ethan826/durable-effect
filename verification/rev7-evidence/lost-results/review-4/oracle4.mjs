import { createRequire } from "node:module"; import { pathToFileURL } from "node:url"
const req = createRequire(new URL("../../../../package.json", import.meta.url))
const E = await import(pathToFileURL(req.resolve("effect")).href); const { Effect, Exit, Fiber, Scheduler } = E
const arg = (k, d) => (process.argv.find((a) => a.startsWith(`--${k}=`)) ?? `=${d}`).split("=")[1]
const MUT = arg("mutant", "none"), ONLY = arg("op", ""), MAXLEN = 14, MAXH = +arg("maxh", "15000")
const FS = ["noop", "fail", "step", "step2", "tstep", "nest", "never"], LEAVES = ["plain", ...FS], OPS = ["all", "race", "raceFirst", "seq", "timeout", "shared", "cached", "detach", "child", "scoped", "detach2", "detachThen"], TOPS = ["none", "sandboxRetry1", "catchCause", "ensuring", "unint"]
const attempt = (p, path) => {
  const q = [], live = new Set(), seen = new WeakSet(), open = new Map(), dropped = new Set(), T = [], ids = {}
  let closing = null, root, exited = false, started = 0, ended_ = 0, waitingAtClose = []; const log = (e) => T.push(e)
  const drain = () => { let k = 0; while (q.length) { if (++k > 20000) throw new Error("queue never empties"); q.shift()() } }
  const scheduler = { executionMode: "sync", shouldYield: (f) => { if (!seen.has(f)) { seen.add(f); live.add(f); f.addObserver(() => live.delete(f)); if (closing) { f.interruptUnsafe(); return true } } return f.currentOpCount >= 2048 }, makeDispatcher: () => ({ scheduleTask: (t) => q.push(t), flush() {} }) }
  const issue = (name, kind) => Effect.suspend(() => { const id = `${name}${(ids[name] = (ids[name] ?? 0) + 1) > 1 ? "#" + ids[name] : ""}`
    if (closing && MUT !== "noLatch") { log(["refused", id]); return Effect.die(new Error("durable start refused")) }
    log(["issue", id]); return Effect.callback((resume) => { open.set(id, { resume, kind }); return Effect.sync(() => { open.delete(id); dropped.add(id) }) }) })
  const recovery = (f, id) => { const s = (k) => leaf(`${id}.r${k}`, "plain", "step")
    const body = f === "noop" ? Effect.succeed("rec") : f === "fail" ? Effect.fail("recovery failed") : f === "step" ? s(1) : f === "step2" ? Effect.andThen(s(1), s(2)) : f === "never" ? Effect.never : f === "tstep" ? Effect.raceFirst(s(1), issue(`${id}.t`, "timer")) : leaf(`${id}.r1`, "step", "step")
    return Effect.suspend(() => { log(["recStart", id]); started++; return Effect.onExit(body, (x) => Effect.sync(() => { ended_++; log(["recEnd", id, Exit.isSuccess(x) ? "ok" : x.cause.reasons.every((r) => r._tag === "Interrupt") ? "interrupted" : "failed"]) })) }) }
  const leaf = (name, f, kind = "run") => { const wait = issue(name, kind)
    const after = (r) => r?.lost !== undefined && f !== "plain" ? recovery(f, r.lost) : Effect.succeed(r)
    if (MUT === "interruptible") return Effect.flatMap(wait, after)
    if (MUT === "perWait") return wait
    return Effect.uninterruptibleMask((restore) => Effect.flatMap(restore(wait), after)) }
  const perWait = (e, f) => MUT === "perWait" ? Effect.flatMap(e, (r) => r?.lost !== undefined && f !== "plain" ? recovery(f, r.lost) : Effect.succeed(r)) : e
  const [op, fa, fb, top] = p, a = leaf("a", fa), b = leaf("b", fb), A = perWait(a, fa), B = perWait(b, fb)
  const both = (l) => Effect.all(l, { concurrency: "unbounded" })
  const body = { all: () => both([A, B]), race: () => Effect.race(A, B), raceFirst: () => Effect.raceFirst(A, B), seq: () => Effect.andThen(A, B),
    timeout: () => Effect.andThen(Effect.raceFirst(A, issue("timer", "timer")), B),
    shared: () => Effect.gen(function* () { const f = yield* Effect.forkChild(a); return yield* both([perWait(Fiber.join(f), fa), perWait(Fiber.join(f), fa), B]) }),
    cached: () => Effect.gen(function* () { const c = yield* Effect.cached(a); return yield* both([perWait(c, fa), perWait(c, fa), B]) }),
    detach: () => Effect.andThen(Effect.forkDetach(A), B), child: () => Effect.andThen(Effect.forkChild(A), B), scoped: () => Effect.scoped(Effect.andThen(Effect.forkScoped(A), B)), detach2: () => Effect.andThen(Effect.andThen(Effect.forkDetach(A), Effect.forkDetach(B)), issue("w", "timer")), detachThen: () => Effect.andThen(Effect.forkDetach(Effect.andThen(A, B)), issue("w", "timer")) }[op]()
  const prog = { none: (e) => e, sandboxRetry1: (e) => Effect.retry(Effect.sandbox(e), { times: 1 }), catchCause: (e) => Effect.catchCause(e, () => Effect.succeed("caught")), ensuring: (e) => Effect.ensuring(e, Effect.ignore(issue("fin", "timer"))), unint: Effect.uninterruptible }[top](body)
  const close = (why) => { if (closing) return; closing = why; waitingAtClose = why === "exit" ? [...open.keys()].filter((k) => /^[ab](#\d+)?$/.test(k) && recOf(p, k)) : []; log(["closing", why]); for (const f of [...live]) f.interruptUnsafe(); drain() }
  const settle = () => { drain(); if (closing) return; if (root.pollUnsafe() && !exited) { exited = true; log(["rootExit"]) }
    if (exited && (MUT === "noHold" || (MUT === "holdFirst" ? started === 0 || ended_ > 0 : started === ended_))) close("exit")
    else if (!exited && !open.size && !dropped.size) { log(["violation", "blocked"]); close("violation") } }
  root = Effect.runFork(prog, { scheduler }); settle()
  for (const [id, how] of path) {
    if (id === "CANCEL") { log(["cancel", exited ? "held" : "open"]); if (!exited) root.interruptUnsafe(); else if (MUT === "cancelHits") for (const f of [...live]) f.interruptUnsafe(); settle(); continue }
    if (dropped.has(id)) { dropped.delete(id); log(["consume", id, how, "nobody"]); settle(); continue }
    const o = open.get(id); open.delete(id); log(["consume", id, how, "awaited"]); const hasRec = recOf(p, id)
    if (how === "lost" && !hasRec) { if (MUT === "deliverDefect") { log(["violation", id]); o.resume(Effect.die(new Error("lost"))); settle(); continue }
      if (MUT === "swallow") { o.resume(Effect.succeed("fine")); settle(); continue }
      log(["violation", id]); close("violation"); break }
    o.resume(how === "ok" ? Effect.succeed("v") : how === "terminal" ? Effect.fail("terminal") : Effect.succeed({ lost: id })); settle() }
  const x = root.pollUnsafe(), ended = closing !== null
  const defect = closing === "violation" || T.some((e) => e[0] === "refused") || (ended && live.size > 0)
  return { T, open: ended ? [] : [...open].map(([id, o]) => [id, o.kind]), dropped: ended ? [] : [...dropped], ended, completes: ended && !defect, stuck: !ended && !open.size && !dropped.size, waitingAtClose, x } }
const recOf = (p, id) => { const base = id.replace(/#\d+$/, ""), f = base[0] === "a" ? p[1] : base[0] === "b" ? p[2] : "plain"; if (/^[ab](#\d+)?$/.test(id)) return f !== "plain"; return f === "nest" && /^[ab](#\d+)?\.r1(#\d+)?$/.test(id) }
const S = { programs: 0, histories: 0, capped: 0, long: 0, stuck: 0, loops: 0, heldCancels: 0 }, F = {}
const note = (k, p, path, T) => { const f = (F[k] ??= { n: 0, ex: [] }); f.n++; const s = `${p.join(" ")}  <= ${path.map((e) => e.join("=")).join(", ")}`; f.ex.push(s); f.ex.sort((a, b) => a.length - b.length); f.ex.length = Math.min(f.ex.length, 5) }
// The judge: reads the trace only.
const judge = (p, path, r) => { S.histories++; const T = r.T, at = (f) => T.findIndex(f), v = at((e) => e[0] === "violation"), exit = at((e) => e[0] === "rootExit")
  for (const e of T) if (e[0] === "consume" && e[2] === "lost" && e[3] === "awaited" && r.completes && !T.some((s) => s[0] === "recStart" && s[1] === e[1])) note("P4 VIOLATED", p, path)
  const starts = {}; for (const e of T) if (e[0] === "recStart") starts[e[1]] = (starts[e[1]] ?? 0) + 1
  if (Object.values(starts).some((k) => k > 1)) note("P5a VIOLATED", p, path)
  for (const id of Object.keys(starts)) { const ei = at((e) => e[0] === "recEnd" && e[1] === id), end = T[ei]
    if (!end || end[2] === "interrupted") note(end && (v < 0 || ei < v) && (exit < 0 || ei < exit) ? "P5b VIOLATED by a cancel, race or sibling" : v >= 0 ? "P5b stopped by another run's violation" : exit >= 0 ? `P5b stopped by the root's exit (invocation ${r.completes ? "COMPLETES" : "is a defect"})` : "P5b VIOLATED by a cancel, race or sibling", p, path)
    else if (end[2] === "failed" && r.completes && Exit.isSuccess(r.x)) note("INFO recovery failed, root SUCCEEDS", p, path) }
  if (v >= 0 && T.slice(v).some((e) => e[0] === "issue")) note("P6 VIOLATED", p, path)
  if (r.completes) for (const e of T) if (e[0] === "consume" && e[2] === "lost" && e[3] === "nobody") note("INFO lost, delivered to nobody, invocation completes", p, path)
  if (r.completes && exit >= 0 && T.slice(exit).some((e) => e[0] === "issue" && /^[ab](#\d+)?$/.test(e[1]))) note("INFO a body run is issued after the root's exit, invocation completes", p, path)
  if (r.completes && r.waitingAtClose.length) note("INFO a run with a recovery is still awaited when closing begins, invocation completes", p, path)
  if (T.some((e) => e[0] === "cancel" && e[1] === "held")) { S.heldCancels++; const q = attempt(p, path.filter((e) => e[0] !== "CANCEL")), k = (t) => JSON.stringify(t.filter((e) => e[0] !== "cancel")); if (k(q.T) !== k(T) || String(q.x) !== String(r.x) || q.completes !== r.completes) note("C30 VIOLATED", p, path) }
  if (!r.completes && v < 0) note("INFO defect without a lost-result violation", p, path) }
const explore = (p, path, cancelled, c) => { if (c.h >= MAXH) { if (!c.cap) { c.cap = true; S.capped++ } return }
  let r; try { r = attempt(p, path) } catch (e) { S.loops++; note("INFO " + e.message, p, path); return }
  if (r.ended) { c.h++; return judge(p, path, r) }
  if (r.stuck) { S.stuck++; note(`HANG nothing pending, no violation${r.T.some((e) => e[0] === "rootExit") ? ", exit held" : ""}`, p, path); return }
  if (path.length >= MAXLEN) { S.long++; return }
  for (const [id, kind] of r.open) for (const how of kind === "timer" ? ["ok"] : kind === "step" ? ["ok", "lost", "terminal"] : ["ok", "lost"]) explore(p, [...path, [id, how]], cancelled, c)
  // a dropped result reaches nobody; only a body run's lost one is worth a branch, and its order cannot matter to handler code
  for (const id of r.dropped) if (/^[ab](#\d+)?$/.test(id) && !path.some((e) => e[0] === id)) { explore(p, [...path, [id, "lost"]], cancelled, c); }
  if (!cancelled) explore(p, [...path, ["CANCEL"]], true, c) }
const t0 = Date.now()
for (const op of OPS.filter((o) => !ONLY || ONLY.split(",").includes(o))) for (const a of LEAVES) for (const b of LEAVES) for (const top of TOPS) { S.programs++; explore([op, a, b, top], [], false, { h: 0 }) }
console.log(`mutant=${MUT} op=${ONLY || "all"} ${((Date.now() - t0) / 1000).toFixed(1)}s`, JSON.stringify(S)); for (const [k, f] of Object.entries(F).sort()) { console.log(`-- ${k}: ${f.n}`); f.ex.forEach((e) => console.log("     " + e)) }
