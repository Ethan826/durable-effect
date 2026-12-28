import { createRequire } from "node:module"; import { pathToFileURL } from "node:url"
const req = createRequire(new URL("../../../../package.json", import.meta.url))
const { Schema: S, Effect, Equal, SchemaTransformation: T } = await import(pathToFileURL(req.resolve("effect")).href)
const trip = (n, schema, v) => { try { const c = S.toCodecJson(schema); const j = JSON.stringify(S.encodeUnknownSync(c)(v)); const back = S.decodeUnknownSync(c)(JSON.parse(j)); console.log(n.padEnd(40), S.toEquivalence(schema)(v, back) ? "SAVED" : "LOST compare", j.slice(0, 90), "| back keys", back && typeof back === "object" ? Reflect.ownKeys(back).join() : back) } catch (e) { console.log(n.padEnd(40), "LOST throws", String(e.message).split("\n")[0].slice(0, 90)) } }
trip("ErrorInstance", S.ErrorInstance(), new Error("boom"))
trip("ErrorInstance + chargeId", S.ErrorInstance(), Object.assign(new Error("boom"), { chargeId: "ch_1" }))
trip("Defect + chargeId", S.Defect(), Object.assign(new Error("boom"), { chargeId: "ch_1" }))
trip("Defect, TypeError with cause", S.Defect(), new TypeError("t", { cause: new Error("c") }))
trip("Defect, plain object", S.Defect(), { a: 1 })
const asyncS = S.String.pipe(S.decodeTo(S.String, T.transformEffect({ decode: (s) => Effect.as(Effect.sleep("1 millis"), s), encode: (s) => Effect.succeed(s) })))
trip("async decode, every value", asyncS, "a")
trip("Uint8Array view", S.Uint8Array, new Uint8Array([1, 2, 3]).subarray(1))
trip("Buffer in Uint8Array", S.Uint8Array, Buffer.from([1, 2]))
trip("BigDecimal", S.BigDecimal, (await import(pathToFileURL(req.resolve("effect")).href)).BigDecimal.fromStringUnsafe("100"))
trip("Map key order / dup by value", S.ReadonlyMap(S.Struct({ a: S.Number }), S.Number), new Map([[{ a: 1 }, 1], [{ a: 1 }, 2]]))
trip("Set of equal structs", S.ReadonlySet(S.Struct({ a: S.Number })), new Set([{ a: 1 }, { a: 1 }]))
// false LOST: nothing about the saved value is wrong
const v = { meta: { a: 1 } }; Equal.equals(v.meta, { a: 1 }); v.meta.a = 2
trip("Unknown field hashed, then mutated", S.Struct({ meta: S.Unknown }), v)
const u = { meta: { a: 2 } }; trip("control: same value never hashed", S.Struct({ meta: S.Unknown }), u)
// #64's build check draws values from the Schema: does it see the union that drops a declared field?
const Loose = S.Union([S.Struct({ status: S.String }), S.Struct({ status: S.String, chargeId: S.String })])
const c = S.toCodecJson(Loose), eq = S.toEquivalence(Loose)
trip("union, 2nd member", Loose, { status: "ok", chargeId: "ch_1" })
trip("union, longer member first", S.Union([S.Struct({ status: S.String, chargeId: S.String }), S.Struct({ status: S.String })]), { status: "ok", chargeId: "ch_1" })
try { const A = S.toArbitrary ?? S.toArbitraryLazy; const fc = await import(pathToFileURL(req.resolve("fast-check")).href).catch(() => null)
  if (!fc || !A) console.log("arbitrary not run", !!fc, !!A); else { const gen = A(Loose); const arb = typeof gen === "function" ? gen(fc) : gen; let lossy = 0, caught = 0
  for (const x of (fc.sample ?? fc.default.sample)(arb, 500)) { const back = S.decodeUnknownSync(c)(JSON.parse(JSON.stringify(S.encodeUnknownSync(c)(x)))); if ("chargeId" in x && !("chargeId" in back)) { lossy++; if (!eq(x, back)) caught++ } }
  console.log("500 generated values: lost chargeId", lossy, "caught by the equivalence", caught) } } catch (e) { console.log("arbitrary failed", e.message) }
