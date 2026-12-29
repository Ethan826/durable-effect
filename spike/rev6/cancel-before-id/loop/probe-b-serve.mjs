// Option (b) probe: an attach after the callee's idempotency retention, next
// to a child's own 404. Every field the SDK exposes on the error is logged.
import { appendFileSync } from "node:fs";
const sdk = await import("../../../node_modules/@restatedev/restate-sdk/dist/index.js");
const { service, serve, rpc, TerminalError, RestateError } = sdk;
const log = (line) => appendFileSync(process.env.F1_LOG, line + "\n");
const describe = (p) => p.then(
  (v) => ({ outcome: "resolved", value: v }),
  (e) => ({ outcome: "rejected", name: e?.name, constructor: e?.constructor?.name, code: e?.code,
    message: e?.message, metadata: e?.metadata, cause: e?.cause === undefined ? "undefined" : String(e.cause),
    ownKeys: Object.getOwnPropertyNames(e ?? {}).filter((k) => k !== "stack").sort(),
    isTerminal: e instanceof TerminalError, isRestate: e instanceof RestateError,
    json: JSON.stringify(e), stackFrames: String(e?.stack).split("\n").slice(1, 4).map((l) => l.trim().replace(/\(.*node_modules/, "(node_modules")) }));
const handlers = {
  fast: async () => "ok",
  own404: async () => { throw new TerminalError("not found", { errorCode: 404 }); },
  own404meta: async () => { throw new TerminalError("not found", { errorCode: 404, metadata: { origin: "child" } }); },
};
const t0 = service({ name: "T0", handlers, options: { idempotencyRetention: { milliseconds: 0 } } });
const t1 = service({ name: "T1", handlers, options: { idempotencyRetention: { milliseconds: 1000 } } });
const td = service({ name: "TD", handlers });
const targets = { T0: t0, T1: t1, TD: td };
const parent = service({
  name: "P",
  handlers: {
    go: async (ctx, { target, handler, wait, label }) => {
      const id = ctx.request().id;
      const childId = await ctx.serviceSendClient(targets[target])[handler](rpc.sendOpts({ idempotencyKey: `${id}:1` })).invocationId;
      if (wait > 0) await ctx.sleep(wait);
      const result = await describe(ctx.attach(childId));
      log(JSON.stringify({ label, target, handler, wait, childId, result }));
      return { childId, result };
    },
  },
});
serve({ services: [parent, t0, t1, td], port: Number(process.env.SDK_PORT) });
