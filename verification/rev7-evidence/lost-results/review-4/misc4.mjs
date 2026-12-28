// A3 lists "encoding or decoding throws"; what if the comparison throws? And is a fixed seed enough for the same sample each time?
import { createRequire } from "node:module"; import { pathToFileURL } from "node:url"
const req = createRequire(new URL("../../../../package.json", import.meta.url))
const { Schema: S, Arbitrary, Effect } = await import(pathToFileURL(req.resolve("effect")).href)
const Amount = S.Struct({ cents: S.Unknown }).annotate({ toEquivalence: () => (a, b) => a.cents.toFixed(2) === b.cents.toFixed(2) }), v = { cents: "500" }, c = S.toCodecJson(Amount)
const back = S.decodeUnknownSync(c)(JSON.parse(JSON.stringify(S.encodeUnknownSync(c)(v)))); console.log("encode and decode succeed:", JSON.stringify(back))
try { console.log("compare:", S.toEquivalence(Amount)(v, back)) } catch (e) { console.log("compare THROWS after the closure settled:", e.message) }
const one = () => Effect.runPromise(Arbitrary.sampleEffect(Arbitrary.schema(S.Union([S.String, S.Number])), { count: 200, seed: 7 })).then((x) => x.map(String).join("|")); console.log("same seed, same sample in one process:", (await one()) === (await one()))
