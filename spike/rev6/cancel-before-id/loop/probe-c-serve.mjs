// Option (c) probe: what explicitCancellation changes. Service X has the
// option on; service I is the same code with it off (the control).
import { appendFileSync } from "node:fs";
const sdk = await import("../../../node_modules/@restatedev/restate-sdk/dist/index.js");
const { service, serve, RestatePromise, TerminalError, internal } = sdk;
const log = (line) => appendFileSync(process.env.F1_LOG, line + "\n");
const real = (ms) => new Promise((r) => setTimeout(r, ms));
const show = (p) => p.then((v) => `resolved:${v === undefined ? "void" : JSON.stringify(v)}`,
  (e) => `rejected:${e?.name}:${e?.code}:${e?.message}`);
const child = service({
  name: "Work",
  handlers: {
    work: async (ctx, ms) => { await ctx.run("effect", () => log(`effect ${ctx.request().id}`)); await ctx.sleep(ms); return `worked ${ms}`; },
  },
});
const cancelMember = (ctx) => internal.asInternal(ctx).cancellation()
  .map(() => { throw new TerminalError("explicit cancel", { errorCode: 409 }); });
const handlers = {
  // A cancel arrives at 300 ms while plain awaits (a call, a run, a sleep) are pending.
  ignore: async (ctx) => {
    const trace = [];
    trace.push(`call ${await show(ctx.serviceClient(child).work(2000))}`);
    trace.push(`run ${await show(ctx.run("slow", async () => { await real(300); return "ran"; }))}`);
    trace.push(`sleep ${await show(ctx.sleep(100))}`);
    log(`${ctx.request().id} ignore ${trace.join(" | ")}`);
    return trace;
  },
  // Two cancels arrive during a plain 1 s sleep; then two races, each with a fresh cancellation().
  burst: async (ctx) => {
    const trace = [];
    trace.push(`sleep1000 ${await show(ctx.sleep(1000))}`);
    trace.push(`raceA ${await show(RestatePromise.race([ctx.sleep(400), cancelMember(ctx)]))}`);
    trace.push(`raceB ${await show(RestatePromise.race([ctx.sleep(400), cancelMember(ctx)]))}`);
    trace.push(`raceC ${await show(RestatePromise.race([ctx.sleep(400), cancelMember(ctx)]))}`);
    log(`${ctx.request().id} burst ${trace.join(" | ")}`);
    return trace;
  },
  // One finished call, one pending call, then a cancel; cancelPreviousCalls twice.
  previous: async (ctx) => {
    const trace = [], ci = internal.asInternal(ctx);
    const done = ctx.serviceClient(child).work(1);
    trace.push(`done ${await show(done)}`);
    const pending = ctx.serviceClient(child).work(5000);
    trace.push(`race ${await show(RestatePromise.race([pending, cancelMember(ctx)]))}`);
    trace.push(`cancelPreviousCalls#1 ${(await show(ci.cancelPreviousCalls())).replace(/inv_\w+/g, "inv")}`);
    trace.push(`cancelPreviousCalls#2 ${(await show(ci.cancelPreviousCalls())).replace(/inv_\w+/g, "inv")}`);
    trace.push(`pending ${await show(pending)}`);
    log(`${ctx.request().id} previous ${trace.join(" | ")}`);
    return trace;
  },
  // cancellation() as a race member in a handler that is cancelled.
  member: async (ctx) => {
    const trace = [];
    trace.push(`race ${await show(RestatePromise.race([ctx.sleep(1500), cancelMember(ctx)]))}`);
    trace.push(`sleep ${await show(ctx.sleep(50))}`);
    log(`${ctx.request().id} member ${trace.join(" | ")}`);
    return trace;
  },
};
const explicit = service({ name: "X", handlers, options: { explicitCancellation: true } });
const implicit = service({ name: "I", handlers });
serve({ services: [explicit, implicit, child], port: Number(process.env.SDK_PORT) });
