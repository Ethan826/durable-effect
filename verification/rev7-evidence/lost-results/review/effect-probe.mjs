// In-process, effect 4.1.5. No executor. "lost" is Effect.die(ResultLost) after a counted charge.
import { createRequire } from "node:module"
import { pathToFileURL } from "node:url"
const req = createRequire(new URL("../../../../package.json", import.meta.url))
const E = await import(pathToFileURL(req.resolve("effect")).href)
const { Effect, Exit, Cause, Schedule, Schema, Fiber, Stream, Scope } = E
class ResultLost extends Error { _tag = "ResultLost" }
const mk = () => { const s = { charges: 0, refunds: 0, log: [] }
  s.charge = Effect.suspend(() => { s.charges++; return Effect.die(new ResultLost("lost")) })
  s.refund = Effect.sync(() => { s.refunds++ }); return s }
const other = Effect.as(Effect.sleep("5 millis"), "other")
const show = (x) => { if (Exit.isSuccess(x)) return "SUCCESS " + JSON.stringify(x.value)?.slice(0, 50)
  return x.cause.reasons.map((r) => r._tag + ":" + (r.error?.message ?? r.error ?? r.defect?.message ?? "")).join(" + ") + `  hasDies=${Cause.hasDies(x.cause)}` }
const shapes = {
  "sandbox+retry3": (s) => Effect.retry(Effect.sandbox(s.charge), Schedule.recurs(3)),
  "catchCause->fallback": (s) => Effect.catchCause(s.charge, () => Effect.succeed("fallback")),
  "ignoreCause": (s) => Effect.ignoreCause(s.charge),
  "eventually": (s) => Effect.eventually(s.charge),
  "retryOrElse": (s) => Effect.retryOrElse(s.charge, Schedule.recurs(3), () => Effect.succeed("x")),
  "matchCause": (s) => Effect.matchCause(s.charge, { onFailure: () => "handled", onSuccess: () => "ok" }),
  "firstSuccessOf[charge,charge]": (s) => Effect.firstSuccessOf([s.charge, s.charge]),
  "raceAll": (s) => Effect.raceAll([s.charge, other]),
  "race(charge,charge)": (s) => Effect.race(s.charge, s.charge),
  "raceFirst other wins": (s) => Effect.raceFirst(Effect.andThen(Effect.sleep("20 millis"), s.charge), other),
  "partition": (s) => Effect.partition([1], () => s.charge),
  "validate": (s) => Effect.validate([1], () => s.charge),
  "all mode result": (s) => Effect.all([s.charge, other], { mode: "result", concurrency: 2 }),
  "timeout": (s) => Effect.timeout(s.charge, "1 second"),
  "fork+await exit": (s) => Effect.gen(function* () { const f = yield* Effect.forkChild(s.charge); yield* Fiber.await(f); return "done" }),
  "finalizer dies, body ok": (s) => Effect.ensuring(Effect.succeed("ok"), s.charge),
  "finalizer dies, body fails": (s) => Effect.ensuring(Effect.fail("typed"), s.charge),
  "finalizer dies, body fails, caught": (s) => Effect.catch(Effect.ensuring(Effect.fail("typed"), s.charge), () => Effect.succeed("swallowed")),
  "release dies, use ok": (s) => Effect.scoped(Effect.acquireRelease(Effect.succeed(1), () => s.charge)),
  "release dies, use fails, caught": (s) => Effect.catch(Effect.scoped(Effect.andThen(Effect.acquireRelease(Effect.succeed(1), () => s.charge), Effect.fail("typed"))), () => Effect.succeed("swallowed")),
  "2 releases, last-added dies": (s) => Effect.scoped(Effect.gen(function* () { yield* Effect.addFinalizer(() => s.refund); yield* Effect.addFinalizer(() => s.charge) })),
  "charge lost, then ensuring refund ok": (s) => Effect.ensuring(s.charge, s.refund),
  "charge x + catch typed around both": (s) => Effect.catch(Effect.andThen(s.charge, Effect.fail("no")), () => Effect.succeed("x")),
}
console.log("== shapes")
for (const [n, f] of Object.entries(shapes)) { const s = mk(); let o
  try { o = show(await Effect.runPromiseExit(Effect.timeoutOrElse(f(s), { duration: "2 seconds", orElse: () => Effect.succeed("HUNG") }))) } catch (e) { o = "PROBE ERROR " + e.message }
  console.log(`${n.padEnd(38)} charges=${s.charges} refunds=${s.refunds} ${o}`) }
console.log("== root interrupted while the charge finishes in an uninterruptible region, then is lost")
for (const [n, wrap] of [["uninterruptible", (e) => Effect.uninterruptible(e)], ["acquireRelease", (e, s) => Effect.scoped(Effect.acquireRelease(e, () => s.refund))], ["interrupted finalizer", (e) => Effect.ensuring(Effect.never, e)]]) {
  const s = mk(); const slow = Effect.andThen(Effect.sleep("20 millis"), s.charge)
  const f = Effect.runFork(wrap(slow, s)); await new Promise((r) => setTimeout(r, 5)); f.interruptUnsafe?.() ?? Effect.runFork(Fiber.interrupt(f))
  const x = await Effect.runPromise(Fiber.await(f)); console.log(n.padEnd(38), `charges=${s.charges} refunds=${s.refunds}`, show(x)) }
console.log("== encode: does Schema encoding throw or lose silently, then JSON.stringify")
const enc = (n, S, v) => { let r; try { const e = Schema.encodeUnknownExit(S)(v); r = Exit.isSuccess(e) ? `encoded, JSON=${JSON.stringify(e.value)}` : "encode failed: " + String(Cause.squash(e.cause).message).slice(0, 90).replaceAll("\n", " ") } catch (x) { r = "THREW " + x.message.slice(0, 80) }; console.log(n.padEnd(38), r) }
enc("Number NaN", Schema.Struct({ amount: Schema.Number }), { amount: NaN })
enc("Number Infinity", Schema.Struct({ amount: Schema.Number }), { amount: Infinity })
enc("toCodecJson Number NaN", Schema.toCodecJson(Schema.Struct({ amount: Schema.Number })), { amount: NaN })
enc("Void undefined", Schema.Void, undefined)
enc("Void given 42", Schema.Void, 42)
enc("BigInt (type side)", Schema.BigInt, 1n)
enc("Unknown fn", Schema.Unknown, { f: () => 1 })
enc("Unknown Option", Schema.Unknown, E.Option.some(1))
enc("excess property", Schema.Struct({ a: Schema.Number }), { a: 1, chargeId: "ch_1" })
enc("String lone surrogate", Schema.String, "\ud800")
const enc8 = new TextEncoder(); console.log("lone surrogate UTF-8 round trip equal:", new TextDecoder().decode(enc8.encode("\ud800")) === "\ud800", "| 'é€😀' length", "é€😀".length, "bytes", enc8.encode("é€😀").length)
console.log("== round trip at build versus runtime: decode is stricter than encode for one rare value")
const cents = Schema.String.pipe(Schema.decodeTo(Schema.Number, E.SchemaTransformation.transform({ decode: (s) => Number(s), encode: (n) => n.toFixed(2) })))
const checked = (() => { const e = Schema.encodeUnknownSync(cents); const d = Schema.decodeUnknownSync(cents); return [10.25, 1.005].map((v) => `${v} -> ${JSON.stringify(e(v))} -> ${d(e(v))}`) })(); console.log(checked.join(" ; "))
