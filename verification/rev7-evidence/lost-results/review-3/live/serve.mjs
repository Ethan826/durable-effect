// Plain SDK handlers that act out B1a, B3 and P7 as an executor would. V=1: no onResultLost. V=2: it was added.
// Every invocation first takes a sample whose run name carries #66's fingerprint.
import { appendFileSync } from "node:fs"
const { service, serve, TerminalError, RestatePromise } = await import("../../../../../spike/node_modules/@restatedev/restate-sdk/dist/index.js")
const { LOG, PORT, V } = process.env, v2 = V === "2"
const log = (o) => appendFileSync(LOG, JSON.stringify({ V, ...o }) + "\n"), ms = (n) => new Promise((r) => setTimeout(r, n))
class Violation extends Error {}
const callee = service({ name: "Callee", handlers: { slow: async (ctx, tag) => { log({ tag, exec: "callee" }); await ctx.sleep(4000); log({ tag, exec: "calleeDone" }); return "shipped" } }, options: { explicitCancellation: false } })
const start = async (ctx, c, tag) => { const fp = c === "fingerprint" && v2 ? "app-2" : "app-1"
  await ctx.run(`durable-effect/sample@${fp}`, () => 1)
  // ship runs beside the charge; `state` is what the executor's wrapper knows
  const ac = new AbortController(), state = { entered: false, settled: Promise.withResolvers(), gate: true }
  const mode = { ackWait: "ok", noAck: "ok", noWait: "ok", abort: "abortable", cancelCall: "call", fingerprint: "ok", retryPoll: "retryable", retryGate: "retryable" }[c]
  const charge = ctx.run("charge", async () => { log({ tag, exec: "charge" }); await ms(100); return { lost: { run: "charge" } } })
  let ship
  if (mode === "call") ship = ctx.serviceClient(callee).slow(tag)
  else ship = ctx.run("ship", async () => { if (c === "retryGate" && state.closed) return new Promise(() => {}) // the gate: no entry after the violation
    state.entered = true; log({ tag, exec: "ship" })
    try { if (mode === "abortable") { await Promise.race([ms(1500), new Promise((_, r) => ac.signal.addEventListener("abort", () => r(new TerminalError("aborted by the executor; effect unknown"))))]); return "shipped" }
      await ms(400); if (mode === "retryable") throw new Error("carrier 503"); return "shipped" } finally { state.settled.resolve() } })
  return { charge, ship, ac, state } }
const violation = async (ctx, c, { ship, ac, state }) => { state.closed = true
  if (c === "ackWait" || c === "fingerprint") await ship                       // B3 read with 7.7: until the result is consumed from the race
  if (c === "noAck" && state.entered) await state.settled.promise // B3 to the letter: settled, then the attempt ends
  if (c === "abort") { ac.abort(); await ship.then(() => 0, () => 0) }         // rule 7 interrupts the fiber, 7.2 aborts its run, 7.7 waits
  if (c === "cancelCall") ctx.cancel(await ship.invocationId), await ms(200)    // C13: closing cancels the calls of the fibers it interrupts
  if (c === "retryPoll") await ship.then(() => 0, () => 0)                      // B3 while polling, with no closed gate
  if (c === "retryGate") { await ms(5); if (state.entered) await state.settled.promise }
  throw new Violation("charge ran; its result is lost") }
const t = service({ name: "T", handlers: { go: async (ctx, { c, tag }) => { log({ tag, attempt: true })
  const s = await start(ctx, c, tag); await RestatePromise.race([s.charge, s.ship]) // one race over every pending operation (section 3)
  if (!v2) return violation(ctx, c, s)
  await ctx.run("refund", () => { log({ tag, exec: "refund" }) })
  const got = await s.ship.then((x) => `value:${x}`, (e) => `failure:${e.message}`); log({ tag, got }); return got } },
  options: { explicitCancellation: true, retryPolicy: { initialInterval: 100, maxInterval: 200, maxAttempts: 5, onMaxAttempts: "pause" } } })
serve({ services: [t, callee], port: Number(PORT) })
