// My own check of review 3's F1 and F2 (written without its scripts).
import { createRequire } from "node:module"; import { pathToFileURL } from "node:url"
const req = createRequire(new URL("../../../package.json", import.meta.url))
const { Effect, Schema, Exit, Fiber } = await import(pathToFileURL(req.resolve("effect")).href)
const S = Schema.Union([Schema.Struct({ status: Schema.Literal("ok") }), Schema.Struct({ status: Schema.String, chargeId: Schema.String })])
const c = Schema.toCodecJson(S), v = { status: "ok", chargeId: "ch_1" }
const back = Schema.decodeUnknownSync(c)(JSON.parse(JSON.stringify(Schema.encodeSync(c)(v))))
console.log("F1", JSON.stringify(back), "called equivalent:", Schema.toEquivalence(S)(v, back))
const trial = async (name, wrap) => {
  let refunded = false
  const refund = Effect.andThen(Effect.sleep("30 millis"), Effect.sync(() => { refunded = true }))
  const f = Effect.runFork(Effect.uninterruptible(wrap(refund)))
  await new Promise((r) => setTimeout(r, 5))
  const x = await Effect.runPromise(Fiber.interrupt(f).pipe(Effect.andThen(Fiber.await(f))))
  console.log("F2", name.padEnd(36), "refund finished:", refunded, Exit.isSuccess(x) ? "SUCCESS" : "interrupted/failed")
}
await trial("plain refund", (e) => e)
await trial("refund with timeout", (e) => Effect.timeout(e, "1 hour"))
// Closing interrupts EVERY live fiber, race children included, unlike a parent's interrupt.
let done = false; const kids = []
const slow = Effect.withFiber((fb) => { kids.push(fb); return Effect.andThen(Effect.sleep("30 millis"), Effect.sync(() => { done = true })) })
const f = Effect.runFork(Effect.uninterruptible(Effect.timeout(slow, "1 hour"))); await new Promise((r) => setTimeout(r, 5))
kids.forEach((k) => k.interruptUnsafe()); await Effect.runPromise(Fiber.await(f)); await new Promise((r) => setTimeout(r, 40))
console.log("F2 every live fiber interrupted, refund with timeout, finished:", done)
