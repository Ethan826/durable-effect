import { createRequire } from "node:module"; import { pathToFileURL } from "node:url"
const req = createRequire(new URL("../../../../package.json", import.meta.url))
const { Schema: S, Arbitrary, Effect } = await import(pathToFileURL(req.resolve("effect")).href)
const Loose = S.Union([S.Struct({ status: S.String }), S.Struct({ status: S.String, chargeId: S.String })])
const c = S.toCodecJson(Loose), eq = S.toEquivalence(Loose)
const xs = await Effect.runPromise(Arbitrary.sampleEffect(Arbitrary.schema(Loose), { count: 500, runs: 500, numRuns: 500 }))
let lossy = 0, caught = 0, n = 0
for (const x of xs) { n++; const back = S.decodeUnknownSync(c)(JSON.parse(JSON.stringify(S.encodeUnknownSync(c)(x)))); if ("chargeId" in x && !("chargeId" in back)) { lossy++; if (!eq(x, back)) caught++ } }
console.log({ generated: n, lostChargeId: lossy, caughtByEquivalence: caught })
