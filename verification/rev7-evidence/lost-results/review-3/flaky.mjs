// Does A6's verdict on one Schema depend on the random draw? 40 endpoint builds, 100 samples per member (the design gives no count or seed).
import { createRequire } from "node:module"; import { pathToFileURL } from "node:url"
const req = createRequire(new URL("../../../../package.json", import.meta.url))
const { Schema: S, Arbitrary, Effect } = await import(pathToFileURL(req.resolve("effect")).href)
const build = async (u) => { const c = S.toCodecJson(u); for (const m of u.members) { const eq = S.toEquivalence(m), is = S.is(m)
  for (const v of await Effect.runPromise(Arbitrary.sampleEffect(Arbitrary.schema(m), { count: 100, runs: 100, numRuns: 100 }))) { try { const b = S.decodeUnknownSync(c)(JSON.parse(JSON.stringify(S.encodeUnknownSync(c)(v)))); if (!is(b) || !eq(v, b)) return false } catch { return false } } } return true }
const st = S.Struct
for (const [n, u, reps] of [["Union[String, Number]", S.Union([S.String, S.Number]), 40], ["Union[Date, String]", S.Union([S.Date, S.String]), 40], ["Union[BigInt, String]", S.Union([S.BigInt, S.String]), 40], ["Union[String, Int]", S.Union([S.String, S.Int]), 40],
  ["Union[{status: Literal ok}, {status: String, chargeId}]", S.Union([st({ status: S.Literal("ok") }), st({ status: S.String, chargeId: S.String })]), 40]]) { let ok = 0; for (let i = 0; i < reps; i++) ok += await build(u); console.log(n.padEnd(58), `accepted ${ok} of ${reps} builds`) }
// the unsafe value of the last one, at run time
const u = S.Union([st({ status: S.Literal("ok") }), st({ status: S.String, chargeId: S.String })]), v = { status: "ok", chargeId: "ch_1" }, c = S.toCodecJson(u), b = S.decodeUnknownSync(c)(JSON.parse(JSON.stringify(S.encodeUnknownSync(c)(v))))
console.log("run time:", JSON.stringify(v), "comes back as", JSON.stringify(b), "| union equivalence says", S.toEquivalence(u)(v, b), "| per member that accepts it:", u.members.map((m) => !S.is(m)(v) || (S.is(m)(b) && S.toEquivalence(m)(v, b))).join())
