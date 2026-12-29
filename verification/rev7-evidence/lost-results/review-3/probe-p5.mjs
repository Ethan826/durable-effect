// Effect 4.1.5: can recovery be stopped at the root's exit or by an explicit interruptible region? Public combinators only.
import { createRequire } from "node:module"; import { pathToFileURL } from "node:url"
const req = createRequire(new URL("../../../../package.json", import.meta.url))
const { Effect, Exit, Fiber } = await import(pathToFileURL(req.resolve("effect")).href)
const mk = () => { const q = [], live = new Set(), open = {}, T = []; let step = 0, every = false
  const scheduler = { executionMode: "sync", shouldYield: (f) => { if (!f.__s) { f.__s = 1; live.add(f); f.addObserver(() => live.delete(f)) } return every || f.currentOpCount >= 2048 }, makeDispatcher: () => ({ scheduleTask: (t) => q.push(t), flush() {} }) }
  const op = (n) => Effect.callback((r) => { open[n] = r; return Effect.sync(() => { delete open[n]; T.push(`${n} dropped`) }) })
  const drain = () => { while (q.length) q.shift()() }
  return { q, live, open, T, scheduler, op, drain, setEvery: (b) => { every = b } } }
const run = (m, rec) => Effect.uninterruptibleMask((restore) => Effect.flatMap(restore(m.op("charge")), () => Effect.onExit(rec(m), (x) => Effect.sync(() => m.T.push(`recovery ${Exit.isSuccess(x) ? "finished" : "ended: " + x.cause.reasons.map((r) => r._tag).join("+")}`)))))
const recs = { "refund": (m) => m.op("refund"), "refund, Effect.timeout": (m) => Effect.timeout(m.op("refund"), "1 hour"), "Effect.all of 2, concurrent": (m) => Effect.all([m.op("refund"), m.op("notify")], { concurrency: 2 }), "Effect.all of 2, sequential": (m) => Effect.all([m.op("refund"), m.op("notify")]),
  "Effect.race(refund, other)": (m) => Effect.race(m.op("refund"), m.op("other")), "forEach concurrent": (m) => Effect.forEach(["refund", "x"], (n) => m.op(n), { concurrency: "unbounded" }), "Effect.interruptible(refund)": (m) => Effect.interruptible(m.op("refund")), "acquireUseRelease, use = refund": (m) => Effect.acquireUseRelease(Effect.void, () => m.op("refund"), () => Effect.void) }
for (const [n, rec] of Object.entries(recs)) for (const how of ["root exits, forkDetach", "root exits, forkChild", "cancel while refund runs"]) { const m = mk()
  const root = Effect.runFork(how.startsWith("cancel") ? run(m, rec) : Effect.andThen(how.endsWith("Detach") ? Effect.forkDetach(run(m, rec)) : Effect.forkChild(run(m, rec)), m.op("work")), { scheduler: m.scheduler }); m.drain()
  m.open.charge(Effect.succeed("lost")); m.drain(); if (how.startsWith("cancel")) { root.interruptUnsafe() } else { m.open.work(Effect.void); m.drain(); if (root.pollUnsafe()) for (const f of [...m.live]) f.interruptUnsafe() } m.drain()
  const early = m.T.join(", ") || "still running"; console.log(n.padEnd(34), how.padEnd(26), `| ${early} | root exited: ${!!root.pollUnsafe()} | live fibers: ${m.live.size}`) }
console.log("\n== forced yield at every operation, interrupt after k queued tasks: is there a gap between delivery and the start?")
const late = (m, rec) => Effect.flatMap(m.op("charge"), () => Effect.uninterruptible(rec(m)))
for (const [n, impl] of [["mask around await and recovery", run], ["uninterruptible(recovery) after the await", late]]) { const res = []
  for (let k = 0; k < 14; k++) { const m = mk(); let started = false; const fiber = Effect.runFork(impl(m, () => Effect.sync(() => { started = true })), { scheduler: m.scheduler }); m.drain(); m.setEvery(true); m.open.charge(Effect.succeed("lost")); for (let i = 0; i < k && m.q.length; i++) m.q.shift()(); fiber.interruptUnsafe(); m.drain(); res.push(started ? "S" : "-") }
  console.log(n.padEnd(44), res.join("")) }
