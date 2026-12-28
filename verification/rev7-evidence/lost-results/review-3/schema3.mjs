// A6 and A3 against effect 4.1.5's real Schema. A6 as the design states it: values generated from EACH member must
// survive the WHOLE union's round trip (toCodecJson), judged by that member's own equivalence. N samples per member.
import { createRequire } from "node:module"; import { pathToFileURL } from "node:url"
const req = createRequire(new URL("../../../../package.json", import.meta.url))
const { Schema: S, Arbitrary, Effect, Option, Duration, HashMap, Chunk, Redacted } = await import(pathToFileURL(req.resolve("effect")).href)
const N = 500, enc = (c, v, o) => JSON.stringify(S.encodeUnknownSync(c, o)(v)), dec = (c, j, o) => S.decodeUnknownSync(c, o)(JSON.parse(j))
const sample = async (s) => { const g = await Effect.runPromise(Arbitrary.sampleEffect(Arbitrary.schema(s), { count: N, runs: N, numRuns: N })); return [...g] }
const show = (v) => { try { return JSON.stringify(v, (_, x) => typeof x === "bigint" ? `${x}n` : x === undefined ? "<undefined>" : typeof x === "number" && !Number.isFinite(x) ? String(x) : Object.is(x, -0) ? "-0" : x)?.slice(0, 70) } catch { return String(v) } }
const a6 = async (u) => { const c = S.toCodecJson(u); const out = []
  for (const [i, m] of u.members.entries()) { const eq = S.toEquivalence(m), is = S.is(m); let bad = 0, ex; const vs = await sample(m)
    for (const v of vs) { let ok = false, back; try { back = dec(c, enc(c, v)); ok = is(back) && eq(v, back) } catch (e) { back = "threw " + String(e.message).split("\n")[0] } if (!ok) { bad++; ex ??= `${show(v)} -> ${typeof back === "string" ? back : show(back)}` } }
    out.push(bad ? `member ${i}: ${bad}/${vs.length} e.g. ${ex}` : `member ${i}: 0/${vs.length}`) } return out }
const a3 = (s, v, o) => { try { const c = S.toCodecJson(s), j = enc(c, v, o), back = dec(c, j, o); return (S.toEquivalence(s)(v, back) ? "SAVED as " : "LOST(compare) ") + j } catch (e) { return "LOST(threw) " + String(e.message).split("\n")[0].slice(0, 80) } }
const st = S.Struct
class Node extends S.Class("Node")({ v: S.Number }) {}
const Tree = st({ v: S.Int, kids: S.Array(S.suspend(() => Tree)) })
const Expr = S.Union([st({ _tag: S.tag("Lit"), n: S.Int }), st({ _tag: S.tag("Neg"), e: S.suspend(() => Expr) })])
const safe = { "tagged union": () => S.Union([st({ _tag: S.tag("Ok"), id: S.String }), st({ _tag: S.tag("Declined"), code: S.String })]),
  "TaggedUnion()": () => S.TaggedUnion({ Ok: { id: S.String }, Declined: { code: S.String } }),
  "NullOr(String)": () => S.NullOr(S.String), "UndefinedOr(Int)": () => S.UndefinedOr(S.Int), "NullishOr(Int)": () => S.NullishOr(S.Int),
  "NullOr(Number)": () => S.NullOr(S.Number), "NullOr(Finite)": () => S.NullOr(S.Finite), "Literals": () => S.Literals(["a", "b"]),
  "Union[String,Int]": () => S.Union([S.String, S.Int]), "Union[String,Number]": () => S.Union([S.String, S.Number]), "Union[Boolean,String]": () => S.Union([S.Boolean, S.String]),
  "Union[Date,String]": () => S.Union([S.Date, S.String]), "Union[String,Date]": () => S.Union([S.String, S.Date]), "Union[BigInt,String]": () => S.Union([S.BigInt, S.String]), "Union[String,BigInt]": () => S.Union([S.String, S.BigInt]),
  "Union[NumberFromString,String]": () => S.Union([S.NumberFromString, S.String]), "NullOr(UndefinedOr(Int))": () => S.NullOr(S.UndefinedOr(S.Int)),
  "recursive tagged": () => Expr, "NullOr(recursive struct)": () => S.NullOr(Tree), "NullOr(Class)": () => S.NullOr(Node), "NullOr(Option(Int))": () => S.NullOr(S.Option(S.Int)),
  "Union[{a?},{b?}]": () => S.Union([st({ a: S.optional(S.String) }), st({ b: S.optional(S.String) })]) }
console.log("== A6 on ordinary Schemas (refused if any member has failures)")
for (const [n, f] of Object.entries(safe)) { try { const r = await a6(f()); console.log(n.padEnd(32), r.every((x) => x.includes(": 0/")) ? "accepted" : "REFUSED ", r.filter((x) => !x.includes(": 0/")).join(" | ")) } catch (e) { console.log(n.padEnd(32), "ERROR", String(e.message).split("\n")[0].slice(0, 120)) } }
console.log("\n== unions that can drop a declared field: does A6 see it, and does A3 at run time?")
const unsafe = [["design's own example", S.Union([st({ status: S.String }), st({ status: S.String, chargeId: S.String })]), { status: "ok", chargeId: "ch_1" }],
  ["Literal ok first", S.Union([st({ status: S.Literal("ok") }), st({ status: S.String, chargeId: S.String })]), { status: "ok", chargeId: "ch_1" }],
  ["Int code 0 first", S.Union([st({ code: S.Literal(200) }), st({ code: S.Int, chargeId: S.String })]), { code: 200, chargeId: "ch_1" }],
  ["currency literal first", S.Union([st({ currency: S.Literal("USD"), amount: S.Int }), st({ currency: S.String, amount: S.Int, chargeId: S.String })]), { currency: "USD", amount: 5, chargeId: "ch_1" }]]
for (const [n, s, v] of unsafe) { console.log(n.padEnd(24), "A6:", (await a6(s)).join(" | ")); console.log("".padEnd(24), "A3:", show(v), a3(s, v)); console.log("".padEnd(24), "A3 with onExcessProperty error:", a3(s, v, { onExcessProperty: "error" })) }
console.log("\n== struct with an undeclared property, default and strict"); console.log(a3(st({ status: S.String }), { status: "ok", chargeId: "ch_1" }), "|", a3(st({ status: S.String }), { status: "ok", chargeId: "ch_1" }, { onExcessProperty: "error" }))
console.log("\n== P9: valid values, is {lost} false?")
class Foo { constructor(a) { this.a = a } }
const p9 = [["Number NaN", S.Number, NaN], ["NaN in struct", st({ a: S.Number }), { a: NaN }], ["-0", S.Number, -0], ["Unknown NaN", S.Unknown, { a: NaN }], ["Unknown Date", S.Unknown, { at: new Date(0) }], ["Unknown {a: undefined}", S.Unknown, { a: undefined }], ["Unknown plain", S.Unknown, { a: [1] }],
  ["Void given 42", S.Void, 42], ["Void undefined", S.Void, undefined], ["Any class", S.Any, new Foo(1)], ["ErrorInstance+field", S.ErrorInstance?.(), Object.assign(new Error("x"), { id: 1 })], ["Option(Unknown)", S.Option(S.Unknown), Option.some({ a: 1 })],
  ["Duration infinity", S.Duration, Duration.infinity], ["ReadonlySet of structs, order", S.ReadonlySet(st({ a: S.Int })), new Set([{ a: 1 }, { a: 2 }])], ["HashMap struct key", S.HashMap(st({ a: S.Int }), S.Int), HashMap.make([{ a: 1 }, 1])], ["URL", S.URL, new URL("http://a/")], ["RegExp", S.RegExp, /a/g], ["Redacted", S.Redacted(S.String), Redacted.make("x")],
  ["transform non-injective (Trim, valid)", S.Trim, "a"], ["Option none in Unknown", S.Unknown, { o: Option.none() }], ["Tree", Tree, { v: 1, kids: [{ v: 2, kids: [] }] }]]
for (const [n, s, v] of p9) { if (!s) { console.log(n.padEnd(38), "no such schema"); continue } console.log(n.padEnd(38), a3(s, v)) }
console.log("instanceOf(Foo)".padEnd(38), (() => { try { return a3(S.instanceOf(Foo), new Foo(1)) } catch (e) { return "ERROR " + e.message } })())
console.log("declare(isFoo)".padEnd(38), (() => { try { return a3(S.declare((x) => x instanceof Foo), new Foo(1)) } catch (e) { return "ERROR " + e.message } })())
