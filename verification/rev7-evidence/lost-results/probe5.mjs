// My own check of review 4's N4 and N5 (written without its scripts).
import { createRequire } from "node:module"; import { pathToFileURL } from "node:url"
const req = createRequire(new URL("../../../package.json", import.meta.url))
const { Effect, Schema, Cause, SchemaTransformation: T } = await import(pathToFileURL(req.resolve("effect")).href)
class TerminalError extends Error {}
for (const [n, e] of Object.entries({
  "rejected promise": Effect.promise(() => Promise.reject(new TerminalError("declined"))),
  "throw in sync": Effect.sync(() => { throw new TerminalError("declined") }),
  "typed failure": Effect.fail(new TerminalError("declined")) })) {
  const x = await Effect.runPromiseExit(e)
  console.log("N5", n.padEnd(18), x.cause.reasons.map((r) => r._tag).join(","))
}
const Short = Schema.String.pipe(Schema.decodeTo(Schema.Struct({ status: Schema.Literal("ok") }), T.transform({ decode: () => ({ status: "ok" }), encode: (v) => v.status })))
const U = Schema.Union([Short, Schema.Struct({ status: Schema.String, chargeId: Schema.String })])
for (const [n, S, v] of [["direct", U, { status: "ok", chargeId: "ch_1" }], ["in a Set", Schema.ReadonlySet(U), new Set([{ status: "ok", chargeId: "ch_1" }])]]) {
  const c = Schema.toCodecJson(S), enc = JSON.stringify(Schema.encodeSync(c)(v))
  const back = Schema.decodeUnknownSync(c)(JSON.parse(enc))
  console.log("N4", n.padEnd(9), "saved as", enc, "called equivalent:", Schema.toEquivalence(S)(v, back))
}
