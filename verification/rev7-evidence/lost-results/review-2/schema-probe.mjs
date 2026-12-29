// A2/N2/N6 against effect 4.1.5's real Schema. Two readings of "encodes to bytes":
//  J = JSON.stringify(encode(schema)),  C = JSON.stringify(encode(toCodecJson(schema)))
// verdict: SAVED / LOST(why). "silent" marks SAVED although the decoded value differs observably.
import { createRequire } from "node:module"; import { pathToFileURL } from "node:url"; import { isDeepStrictEqual } from "node:util"
const req = createRequire(new URL("../../../../package.json", import.meta.url))
const E = await import(pathToFileURL(req.resolve("effect")).href)
const { Schema: S, Effect, Option, Redacted, Equal, HashMap, SchemaTransformation: T, Duration, DateTime, BigDecimal, Result, Chunk, SchemaGetter } = E
const te = new TextEncoder(), td = new TextDecoder()
const go = (codec, schema, v) => { let stage = "encode"; try {
    const j = JSON.stringify(S.encodeUnknownSync(codec)(v)); if (j === undefined) return "LOST encode gives undefined"
    const bytes = te.encode(j); stage = "decode"
    const back = S.decodeUnknownSync(codec)(JSON.parse(td.decode(bytes))); stage = "compare"
    const eq = S.toEquivalence(schema)(v, back)
    if (!eq) return "LOST compare  " + j.slice(0, 50)
    const same = isDeepStrictEqual(v, back)
    return (same ? "SAVED         " : "SAVED *silent*") + " " + j.slice(0, 50) + (same ? "" : "  back=" + (() => { try { return E.Inspectable?.toStringUnknown?.(back, 0) ?? String(back) } catch { return "?" } })())
  } catch (e) { return `LOST ${stage} throws: ` + String(e.message).split("\n")[0].slice(0, 70) } }
const row = (n, mk, v) => { let schema; try { schema = mk() } catch (e) { return console.log(n.padEnd(44), "SCHEMA ERROR", e.message) }
  let c; try { c = S.toCodecJson(schema) } catch (e) { c = undefined }
  const val = typeof v === "function" && v.mk ? v() : v
  console.log(n.padEnd(44), "J:", go(schema, schema, val)); console.log("".padEnd(44), "C:", c ? go(c, schema, val) : "toCodecJson threw") }
const st = (x) => S.Struct({ x })
class Charge extends S.Class("Charge")({ id: S.String, amount: S.Number }) {}
class Money { constructor(c) { this.cents = c } plus(o) { return new Money(this.cents + o.cents) } }
console.log("effect", E.Version ? "4.1.5" : "")
row("Date", () => st(S.Date), { x: new Date(0) })
row("Date invalid", () => st(S.Date), { x: new Date(NaN) })
row("DateFromString", () => st(S.DateFromString), { x: new Date(5) })
row("DateTimeUtc", () => st(S.DateTimeUtc), { x: DateTime.makeUnsafe(5) })
row("Duration", () => st(S.Duration), { x: Duration.millis(1500) })
row("Duration sub-ms", () => st(S.Duration), { x: Duration.nanos(1500n) })
row("BigDecimal 1.10", () => st(S.BigDecimal), { x: BigDecimal.fromStringUnsafe("1.10") })
row("BigInt", () => st(S.BigInt), { x: 12n })
row("Number NaN", () => st(S.Number), { x: NaN })
row("Number Infinity", () => st(S.Number), { x: Infinity })
row("Number -0", () => st(S.Number), { x: -0 })
row("optionalKey absent", () => st(S.optionalKey(S.Number)), {})
row("optional, key present undefined", () => st(S.optional(S.Number)), { x: undefined })
row("optional absent", () => st(S.optional(S.Number)), {})
row("UndefinedOr required, undefined", () => st(S.UndefinedOr(S.Number)), { x: undefined })
row("top-level UndefinedOr undefined", () => S.UndefinedOr(S.Number), undefined)
row("NullOr null", () => st(S.NullOr(S.Number)), { x: null })
row("Array holding undefined", () => S.Array(S.UndefinedOr(S.Number)), [1, undefined])
row("Option some", () => st(S.Option(S.Number)), { x: Option.some(1) })
row("Option none", () => st(S.Option(S.Number)), { x: Option.none() })
row("Option some(undefined)", () => st(S.Option(S.Undefined)), { x: Option.some(undefined) })
row("Redacted", () => st(S.Redacted(S.String)), { x: Redacted.make("k") })
row("Class instance", () => Charge, new Charge({ id: "a", amount: 1 }))
row("Class, plain object literal (type-checks)", () => Charge, { id: "a", amount: 1 })
row("Struct given subclass instance w/ methods", () => S.Struct({ cents: S.Number }), new Money(5))
row("Struct with excess key", () => st(S.Number), { x: 1, chargeId: "ch_1" })
row("nested excess key", () => st(S.Struct({ a: S.Number })), { x: { a: 1, chargeId: "ch_1" } })
row("Unknown: Date", () => st(S.Unknown), { x: new Date(0) })
row("Unknown: {a:undefined}", () => st(S.Unknown), { x: { a: undefined, b: 1 } })
row("Unknown: plain", () => st(S.Unknown), { x: { b: [1, "s", null] } })
row("Any: class instance", () => st(S.Any), { x: new Money(5) })
row("Json", () => st(S.Json), { x: { a: [1] } })
row("Json: {a:undefined}", () => st(S.Json), { x: { a: undefined } })
row("withDecodingDefault, value = default", () => st(S.String.pipe(S.optional, S.withDecodingDefault(Effect.succeed("d")))), { x: "d" })
row("withDecodingDefault, other", () => st(S.String.pipe(S.optional, S.withDecodingDefault(Effect.succeed("d")))), { x: "e" })
row("default, omitted on encode", () => st(S.String.pipe(S.optionalKey, S.withDecodingDefaultKey(Effect.succeed("d"), { encodingStrategy: "omit" }))), { x: "e" })
row("Trimmed transform ' a '", () => st(S.Trim), { x: " a " })
row("NumberFromString", () => st(S.NumberFromString), { x: 0.1 + 0.2 })
row("lone surrogate", () => st(S.String), { x: "\ud800" })
row("Uint8Array", () => st(S.Uint8Array), { x: new Uint8Array([1, 2]) })
row("Map", () => st(S.ReadonlyMap(S.String, S.Number)), { x: new Map([["a", 1]]) })
row("Set", () => st(S.ReadonlySet(S.Number)), { x: new Set([1]) })
row("HashMap", () => st(S.HashMap(S.String, S.Number)), { x: HashMap.make(["a", 1]) })
row("Chunk", () => st(S.Chunk(S.Number)), { x: Chunk.make(1) })
row("Error, plain", () => st(S.Error), { x: new Error("boom") })
row("Error with extra field", () => st(S.Error), { x: Object.assign(new Error("boom"), { chargeId: "c" }) })
row("Defect", () => st(S.Defect()), { x: new Error("boom") })
row("Symbol key ignored", () => st(S.Number), { x: 1, [Symbol("s")]: 2 })
row("Record __proto__", () => S.Record(S.String, S.Number), JSON.parse('{"__proto__":1,"a":2}'))
row("Record undefined value", () => S.Record(S.String, S.UndefinedOr(S.Number)), { a: undefined })
row("Union overlapping structs", () => S.Union([S.Struct({ a: S.Number }), S.Struct({ a: S.Number, b: S.String })]), { a: 1, b: "chargeId" })
class Dec extends S.TaggedError("Dec")("Dec", { code: S.String }) {}
row("TaggedError instance", () => Dec, new Dec({ code: "51" }))
row("overrideToEquivalence always true", () => S.Number.pipe(S.decodeTo(S.Number, T.transform({ decode: (n) => n + 1, encode: (n) => n })), S.overrideToEquivalence(() => () => true)), 5)
row("async decode", () => S.String.pipe(S.decode({ decode: SchemaGetter.transformOrFail((s) => Effect.as(Effect.sleep("1 millis"), s)), encode: SchemaGetter.passthrough() })), "a")
row("Union, declared field b, second member", () => S.Union([S.Struct({ status: S.String }), S.Struct({ status: S.String, chargeId: S.String })]), { status: "ok", chargeId: "ch_1" })
row("Union with array members", () => S.Union([S.Struct({ a: S.optionalKey(S.Number) }), S.Struct({ b: S.Number })]), { b: 7 })
{ // hash cached before a mutation
  const schema = st(S.Unknown); const v = { x: { a: 1 } }; Equal.equals(v.x, { a: 1 }); v.x.a = 2
  row("Unknown, hashed then mutated", () => schema, v)
  const d = new Date(1); Equal.equals(d, new Date(1)); d.setTime(2); row("Date, hashed then mutated", () => st(S.Date), { x: d }) }
{ const k = Symbol.for("u"); const c = {}; c.self = c; row("Unknown cyclic", () => st(S.Unknown), { x: c }) }
{ const v = {}; Object.defineProperty(v, "x", { get: (() => { let n = 0; return () => n++ })(), enumerable: true }); row("getter that changes", () => st(S.Number), v) }
