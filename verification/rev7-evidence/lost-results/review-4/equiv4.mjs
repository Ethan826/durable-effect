// Can the per-member check be the derived equivalence with its union case replaced? Then it reaches inside Set, Map, Option.
import { createRequire } from "node:module"; import { pathToFileURL } from "node:url"
const req = createRequire(new URL("../../../../package.json", import.meta.url))
const { Schema: S, SchemaTransformation: T, Option } = await import(pathToFileURL(req.resolve("effect")).href)
const perMember = (ms) => (a, b) => ms.every((m) => !S.is(m)(a) || (S.is(m)(b) && S.toEquivalence(m)(a, b)))
const ship = S.Struct({ status: S.Literal("ok") }).pipe(S.encodeTo(S.Literal("ok"), T.transform({ decode: () => ({ status: "ok" }), encode: () => "ok" }))), full = S.Struct({ status: S.String, chargeId: S.String })
const u = S.Union([ship, full]), fixed = u.annotate({ toEquivalence: () => perMember([ship, full]) }), v = { status: "ok", chargeId: "ch_1" }
for (const [n, wrap, x] of [["direct", (s) => s, v], ["ReadonlySet", S.ReadonlySet, new Set([v])], ["ReadonlyMap", (s) => S.ReadonlyMap(S.String, s), new Map([["a", v]])], ["Option", S.Option, Option.some(v)], ["Array", S.Array, [v]]]) { const back = (s) => { const c = S.toCodecJson(s); return S.decodeUnknownSync(c)(JSON.parse(JSON.stringify(S.encodeUnknownSync(c)(x)))) }
  console.log(n.padEnd(12), "derived equivalence:", S.toEquivalence(wrap(u))(x, back(wrap(u))), "| union case replaced:", S.toEquivalence(wrap(fixed))(x, back(wrap(fixed)))) }
