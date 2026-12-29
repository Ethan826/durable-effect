// My own check of findings 2, 4 and 5 (written without the reviewer's probe).
import { createRequire } from "node:module"; import { pathToFileURL } from "node:url"
const req = createRequire(new URL("../../../package.json", import.meta.url))
const { Effect, Schedule, Schema, Exit } = await import(pathToFileURL(req.resolve("effect")).href)
let n = 0; class Lost extends Error {}
const charge = Effect.suspend(() => { n++; return Effect.die(new Lost("lost")) })
const run = async (name, e) => { n = 0; const x = await Effect.runPromiseExit(e); console.log(name.padEnd(24), "charges", n, Exit.isSuccess(x) ? "SUCCESS" : "failure") }
await run("retry (control)", Effect.retry(charge, Schedule.recurs(3)))
await run("sandbox then retry", Effect.retry(Effect.sandbox(charge), Schedule.recurs(3)))
await run("race with sibling", Effect.race(charge, Effect.as(Effect.sleep("5 millis"), 1)))
await run("catchCause", Effect.catchCause(charge, () => Effect.succeed(1)))
const enc = Schema.encodeSync(Schema.Struct({ amount: Schema.Number }))
console.log("NaN encodes to", JSON.stringify(enc({ amount: NaN })))
