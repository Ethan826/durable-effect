// How Effect treats the "ran, result lost" defect. Control: the same failure typed.
import { createRequire } from "node:module"
import { pathToFileURL } from "node:url"
const req = createRequire(new URL("../../../package.json", import.meta.url))
const { Effect, Exit, Cause, Schedule, Fiber } = await import(pathToFileURL(req.resolve("effect")).href)
class ResultLost extends Error { constructor(run) { super(`${run} ran; result lost`); this._tag = "ResultLost" } }
const make = (kind) => { const s = { charges: 0, refunds: 0 }
  s.charge = Effect.suspend(() => { s.charges++; const e = new ResultLost("charge"); return kind === "defect" ? Effect.die(e) : Effect.fail(e) })
  s.refund = Effect.sync(() => { s.refunds++ }); return s }
const other = Effect.as(Effect.sleep("5 millis"), "other")
const shapes = {
  retry3: (s) => Effect.retry(s.charge, Schedule.recurs(3)),
  catch: (s) => Effect.catch(s.charge, () => Effect.succeed("swallowed")),
  catchTag: (s) => Effect.catchTag(s.charge, "ResultLost", () => Effect.succeed("swallowed")),
  orElseSucceed: (s) => Effect.orElseSucceed(s.charge, () => "swallowed"),
  option: (s) => Effect.option(s.charge),
  ignore: (s) => Effect.ignore(s.charge),
  result: (s) => Effect.result(s.charge),
  exit: (s) => Effect.exit(s.charge),
  race: (s) => Effect.race(s.charge, other),
  raceFirst: (s) => Effect.raceFirst(s.charge, other),
  all2: (s) => Effect.all([s.charge, other], { concurrency: 2 }),
  forkNotJoined: (s) => Effect.gen(function* () { yield* Effect.forkChild(s.charge); yield* Effect.sleep("5 millis"); return "done" }),
  acquireRelease: (s) => Effect.scoped(Effect.acquireRelease(s.charge, () => s.refund)),
  ensuring: (s) => Effect.ensuring(s.charge, s.refund),
  catchDefect: (s) => Effect.catchDefect(s.charge, (e) => e instanceof ResultLost ? Effect.as(s.refund, "refunded") : Effect.die(e)),
}
const show = (x) => Exit.isSuccess(x) ? `success ${JSON.stringify(x.value)?.slice(0, 60)}` : Cause.hasDies(x.cause) ? "DEFECT reaches root" : "typed failure reaches root"
for (const [name, f] of Object.entries(shapes)) for (const kind of ["defect", "typed"]) {
  const s = make(kind); let out
  try { out = show(await Effect.runPromiseExit(f(s))) } catch (e) { out = "PROBE ERROR " + e.message }
  console.log(`${name.padEnd(15)} ${kind.padEnd(7)} charges=${s.charges} refunds=${s.refunds} ${out}`)
}
