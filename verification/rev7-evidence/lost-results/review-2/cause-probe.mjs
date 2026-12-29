// Which lost results survive into the cause that an OUTER recoverLostResult sees, and what else is in it.
// Runs are callbacks settled by the driver one at a time (one delivery per turn), as revision 6 S7 says.
import { createRequire } from "node:module"; import { pathToFileURL } from "node:url"
const req = createRequire(new URL("../../../../package.json", import.meta.url))
const { Effect, Exit, Cause, Fiber, Deferred, Schedule } = await import(pathToFileURL(req.resolve("effect")).href)
class Lost extends Error { constructor(r) { super(r); this._tag = "Lost"; this.run = r } }
const tick = () => new Promise((r) => setTimeout(r, 2))
const show = (x) => Exit.isSuccess(x) ? "SUCCESS " + JSON.stringify(x.value) : x.cause.reasons.map((r) => r._tag + ":" + (r.error?.run ?? r.error ?? r.defect?.run ?? r.defect ?? "")).join(" + ")
const scenario = async (name, prog, events) => {
  const s = { pend: new Map(), delivered: [], dropped: [], fcalls: [], seen: [] }
  const run = (r) => Effect.callback((resume) => { s.pend.set(r, resume); return Effect.sync(() => { s.pend.delete(r) }) })
  // B4 read literally: innermost-to-outermost catchCause; recover only a cause made of Lost defects alone
  const recover = (e, f) => Effect.catchCause(e, (c) => { s.seen.push(show({ _tag: "Failure", cause: c }))
    return c.reasons.length > 0 && c.reasons.every((r) => r._tag === "Die" && r.defect instanceof Lost)
      ? Effect.suspend(() => { const rs = c.reasons.map((r) => r.defect.run); s.fcalls.push(rs.join(",")); return f(rs) }) : Effect.failCause(c) })
  const fiber = Effect.runFork(prog({ run, recover })); await tick()
  for (const ev of events) { if (ev === "CANCEL") fiber.interruptUnsafe()
    else { const [r, how] = ev.split("="); const k = s.pend.get(r); if (k) { s.pend.delete(r); s.delivered.push(r); k(how === "ok" ? Effect.succeed(r) : how === "fail" ? Effect.fail("typed") : Effect.die(new Lost(r))) } else s.dropped.push(r) }
    await tick() }
  const x = fiber.pollUnsafe?.() ; const out = x ? show(x) : "STILL RUNNING"
  console.log(name.padEnd(50), `delivered=[${s.delivered}] dropped=[${s.dropped}] causeSeen=[${s.seen.join(" | ")}] f(${s.fcalls.join(" ; ")}) root=${out}`)
  if (!x) fiber.interruptUnsafe() }
const ok = () => Effect.succeed("recovered"), C = { concurrency: 2 }
await scenario("all[a,b] concurrent, both lost", ({ run, recover }) => recover(Effect.all([run("a"), run("b")], C), ok), ["a=lost", "b=lost"])
await scenario("all[recover a, recover b], both lost", ({ run, recover }) => Effect.all([recover(run("a"), ok), recover(run("b"), ok)], C), ["a=lost", "b=lost"])
await scenario("all, a lost, b in flight (ok later)", ({ run, recover }) => recover(Effect.all([run("a"), run("b")], C), ok), ["a=lost", "b=ok"])
await scenario("all, uninterruptible siblings, both lost", ({ run, recover }) => recover(Effect.all([Effect.uninterruptible(run("a")), Effect.uninterruptible(run("b"))], C), ok), ["a=lost", "b=lost"])
await scenario("all, a typed fail, b uninterruptible lost", ({ run, recover }) => recover(Effect.all([run("a"), Effect.uninterruptible(run("b"))], C), ok), ["a=fail", "b=lost"])
await scenario("race, a lost, b ok", ({ run, recover }) => recover(Effect.race(run("a"), run("b")), ok), ["a=lost", "b=ok"])
await scenario("race, a lost, b typed fail", ({ run, recover }) => recover(Effect.race(run("a"), run("b")), ok), ["a=lost", "b=fail"])
await scenario("race, both lost", ({ run, recover }) => recover(Effect.race(run("a"), run("b")), ok), ["a=lost", "b=lost"])
await scenario("raceFirst, uninterruptible both lost", ({ run, recover }) => recover(Effect.raceFirst(Effect.uninterruptible(run("a")), Effect.uninterruptible(run("b"))), ok), ["a=lost", "b=lost"])
await scenario("body fails typed, finalizer lost", ({ run, recover }) => recover(Effect.ensuring(Effect.fail("declined"), run("a")), ok), ["a=lost"])
await scenario("body lost, finalizer lost", ({ run, recover }) => recover(Effect.ensuring(run("a"), run("b")), ok), ["a=lost", "b=lost"])
await scenario("acquireRelease, cancel during acquire", ({ run, recover }) => recover(Effect.scoped(Effect.acquireRelease(run("a"), () => Effect.void)), ok), ["CANCEL", "a=lost"])
await scenario("recover(uninterruptible run), cancel first", ({ run, recover }) => recover(Effect.uninterruptible(run("a")), ok), ["CANCEL", "a=lost"])
await scenario("uninterruptible(recover run), cancel first", ({ run, recover }) => Effect.uninterruptible(recover(run("a"), ok)), ["CANCEL", "a=lost"])
await scenario("cancel while f's refund runs", ({ run, recover }) => recover(run("a"), () => run("refund")), ["a=lost", "CANCEL", "refund=ok"])
await scenario("nested: refund in f is lost too", ({ run, recover }) => recover(recover(run("a"), () => run("refund")), ok), ["a=lost", "refund=lost"])
await scenario("fork, joined by two recoverers", ({ run, recover }) => Effect.gen(function* () { const f = yield* Effect.forkChild(run("a")); return yield* Effect.all([recover(Fiber.join(f), ok), recover(Fiber.join(f), ok)], C) }), ["a=lost"])
await scenario("Effect.cached charge, two recoverers", ({ run, recover }) => Effect.gen(function* () { const c = yield* Effect.cached(run("a")); return yield* Effect.all([recover(c, ok), recover(c, ok)], C) }), ["a=lost"])
await scenario("fork not joined, lost", ({ run, recover }) => recover(Effect.gen(function* () { yield* Effect.forkChild(run("a")); return yield* run("b") }), ok), ["a=lost", "b=ok"])
await scenario("joinAll of two", ({ run, recover }) => recover(Effect.gen(function* () { const a = yield* Effect.forkChild(run("a")); const b = yield* Effect.forkChild(run("b")); yield* Effect.forkChild(run("c")); yield* run("d"); return yield* Fiber.joinAll([a, b]) }), ok), ["a=lost", "b=lost", "d=ok"])
await scenario("timeoutOption-like race, lost result queued behind", ({ run, recover }) => recover(Effect.raceFirst(run("t"), run("a")), ok), ["t=ok", "a=lost"])
process.exit(0)
