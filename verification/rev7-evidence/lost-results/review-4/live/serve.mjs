// Plain SDK handlers that act out B3's end of the attempt, and an attempt held open with nothing pending (B5 against S6).
// V=1: no onResultLost (violation). V=2: onResultLost added, resumed on the new deployment.
import { appendFileSync } from "node:fs"
const { service, serve, TerminalError, RestatePromise } = await import("../../../../../spike/node_modules/@restatedev/restate-sdk/dist/index.js")
const { LOG, PORT, V } = process.env, v2 = V === "2"
const log = (o) => appendFileSync(LOG, JSON.stringify({ V, t: Date.now(), ...o }) + "\n"), ms = (n) => new Promise((r) => setTimeout(r, n))
class Violation extends Error {}
const hops = async (n) => { for (let i = 0; i < n; i++) await null }
// what the sibling's closure does, and how the executor learns that it settled
const C = { now: {}, hop10: { hop: 10 }, hop40: { hop: 40 }, hop40macro: { hop: 40, macro: true }, big: { size: 6e6 }, terminal: { fail: "terminal" }, idle: { dur: 6000 }, pastAbort: { dur: 14000 },
  limitDrop: { fail: "retryable", max: 1, drop: true }, limitGive: { fail: "retryable", max: 1 }, count: { fail: "retryable", max: 4, drop: true } }
const settle = async (tag, o, st) => { log({ tag, exec: "ship" }); await ms(o.dur ?? 400)
  if (o.fail === "terminal") return () => { throw new TerminalError("declined") }
  if (o.fail === "retryable") return () => { throw new Error("carrier 503") }
  return () => (o.size ? "x".repeat(o.size) : "shipped") }
const t = service({ name: "T", handlers: {
  go: async (ctx, { c, tag }) => { const o = C[c]; log({ tag, attempt: true })
    const st = { entered: false, settled: Promise.withResolvers(), closed: false }
    const charge = ctx.run("charge", async () => { log({ tag, exec: "charge" }); await ms(100); return { lost: 1 } })
    const ship = ctx.run("ship", async () => { if (st.closed) return new Promise(() => {}); st.entered = true
      const end = await settle(tag, o, st); st.settled.resolve(); await hops(o.hop ?? 0) // the executor hears "settled" before the SDK gets the outcome
      if (st.closed && o.drop) return new Promise(() => {}); return end() }, o.max ? { maxRetryAttempts: o.max } : {})
    await RestatePromise.race([charge, ship])
    if (!v2) { st.closed = true; await ms(5); if (st.entered) await st.settled.promise; if (o.macro) await new Promise((r) => setImmediate(r)); throw new Violation("charge ran; its result is lost") }
    await ctx.run("refund", () => { log({ tag, exec: "refund" }) })
    const got = await ship.then((x) => `value:${String(x).slice(0, 8)}`, (e) => `failure:${e.message}`); log({ tag, got }); return got },
  hang: async (ctx, { tag }) => { log({ tag, attempt: true }); await ctx.run("refund-step", () => { log({ tag, exec: "charge" }) }); await new Promise(() => {}) } },
  options: { explicitCancellation: true, inactivityTimeout: 1500, abortTimeout: 8000, retryPolicy: { initialInterval: 100, maxInterval: 200, maxAttempts: 3, onMaxAttempts: "pause" } } })
serve({ services: [t], port: Number(PORT) })
