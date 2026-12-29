// Live probes of the design's journal-facing premises. Plain SDK handlers model
// the wrapper of steps 1-4; there is no executor. Every closure logs each entry.
import { appendFileSync, existsSync } from "node:fs"
const sdk = await import("../../../../spike/node_modules/@restatedev/restate-sdk/dist/index.js")
const { service, serve, TerminalError, RetryableError, serde } = sdk
const { LOG, SDK_PORT, FLAG } = process.env
const log = (o) => appendFileSync(LOG, JSON.stringify(o) + "\n")
const KEY = "durable-effect/lost"
class Lost extends Error {}
const lost = (run) => new TerminalError(`${run} ran; result lost`, { metadata: { [KEY]: JSON.stringify({ run, settled: "success", reason: "encode" }) } })
// step 4 as written: classification by the reserved key alone
const classify = (e) => (e instanceof TerminalError && e.metadata?.[KEY] ? "LOST" : e instanceof TerminalError ? "terminal" : "other")
const run = (ctx, tag, f, o) => ctx.run("charge", async () => { log({ tag, exec: "charge" }); return f() }, o)
const seen = async (tag, p) => { try { const v = await p; log({ tag, got: "value", v: v instanceof Uint8Array ? v.length : v }); return "value" } catch (e) { log({ tag, got: classify(e), msg: String(e.message).slice(0, 60), meta: e.metadata }); return classify(e) } }
const bin = { serde: serde.binary }
const callee = service({ name: "Callee", handlers: { f: async () => { throw lost("someone-elses-run") } } })
const cases = {
  bigint: (ctx, tag) => seen(tag, run(ctx, tag, () => 1n)),
  metaNumber: (ctx, tag) => seen(tag, run(ctx, tag, () => { throw new TerminalError("declined", { metadata: { amount: 5 } }) })),
  metaString: (ctx, tag) => seen(tag, run(ctx, tag, () => { throw new TerminalError("declined", { metadata: { amount: "5" } }) })),
  bigMessage: (ctx, tag) => seen(tag, run(ctx, tag, () => { throw new TerminalError("x".repeat(2 << 20)) })),
  bytes: (ctx, tag, n) => seen(tag, run(ctx, tag, () => new Uint8Array(n), bin)),
  nan: (ctx, tag) => seen(tag, run(ctx, tag, () => ({ amount: NaN }))),
  many: async (ctx, tag, n) => { for (let i = 0; i < n; i++) await seen(`${tag}`, ctx.run(`r${i}`, async () => { log({ tag, exec: `r${i}` }); return new Uint8Array(900000) }, bin)); await ctx.sleep(1500); log({ tag, done: true }) },
  forged: (ctx, tag) => seen(tag, run(ctx, tag, () => { throw lost("never-ran") })),
  forgedRetryable: (ctx, tag) => seen(tag, run(ctx, tag, () => { throw new RetryableError("declined, no charge", { metadata: lost("x").metadata }) }, { maxRetryAttempts: 1 })),
  forgedCall: (ctx, tag) => seen(tag, ctx.serviceClient(callee).f()),
  lostPause: async (ctx, tag) => { if (await seen(tag, run(ctx, tag, () => { throw lost("charge") })) === "LOST") throw new Lost("defect at root") },
  // v1 leaves the defect alone; once FLAG exists the "new deployment" catches it and refunds
  fixNoFinalizer: async (ctx, tag) => { await seen(tag, run(ctx, tag, () => { throw lost("charge") })); if (!existsSync(FLAG)) throw new Lost("defect"); await ctx.run("refund", () => log({ tag, exec: "refund" })); log({ tag, done: true }) },
  fixFinalizer: async (ctx, tag) => { await seen(tag, run(ctx, tag, () => { throw lost("charge") })); if (!existsSync(FLAG)) { await ctx.run("releaseHold", () => log({ tag, exec: "releaseHold" })); throw new Lost("defect") } await ctx.run("refund", () => log({ tag, exec: "refund" })); log({ tag, done: true }) },
}
const t = service({ name: "T", handlers: { go: async (ctx, { c, tag, n }) => { log({ tag, attempt: true }); return cases[c](ctx, tag, n) } },
  options: { explicitCancellation: true, retryPolicy: { initialInterval: 100, maxInterval: 200, maxAttempts: 4, onMaxAttempts: "pause" } } })
serve({ services: [t, callee], port: Number(SDK_PORT) })
