// My own check of review 2's F1 and F4, and of recovery as part of the run (written without its scripts).
import { createRequire } from "node:module"; import { pathToFileURL } from "node:url"
const req = createRequire(new URL("../../../package.json", import.meta.url))
const { Effect, Schema, Exit, Fiber } = await import(pathToFileURL(req.resolve("effect")).href)
class Lost extends Error {}
let refunds = 0
const refund = Effect.sync(() => { refunds++ })
const recover = (e) => Effect.catchDefect(e, (d) => d instanceof Lost ? refund : Effect.die(d))
const charge = Effect.andThen(Effect.sleep("2 millis"), Effect.die(new Lost("lost")))
const go = async (name, e) => { refunds = 0; const x = await Effect.runPromiseExit(e); console.log(name.padEnd(34), "refunds", refunds, Exit.isSuccess(x) ? "SUCCESS" : "failure") }
const twoJoins = (body, wrap) => Effect.gen(function* () { const f = yield* Effect.forkChild(body); return yield* Effect.all([wrap(Fiber.join(f)), wrap(Fiber.join(f))], { concurrency: 2 }) })
await go("F1 recover around each join", twoJoins(charge, recover))
await go("recovery inside the run", twoJoins(recover(charge), (e) => e))
const S = Schema.Union([Schema.Struct({ status: Schema.String }), Schema.Struct({ status: Schema.String, chargeId: Schema.String })])
const v = { status: "ok", chargeId: "ch_1" }, c = Schema.toCodecJson(S)
const back = Schema.decodeUnknownSync(c)(JSON.parse(JSON.stringify(Schema.encodeSync(c)(v))))
console.log("F4 union value comes back as", JSON.stringify(back), "equivalent:", Schema.toEquivalence(S)(v, back))
