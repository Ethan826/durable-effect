// Loop harness for env audit F-1 (cancel signal journaled before a call's
// invocation id). VARIANT picks how the parent issues its child call:
//   baseline  plain ctx.call, implicit cancellation (today's shape)
//   b         keyed one-way send, result awaited through ctx.attach
//   c         plain ctx.call, explicitCancellation, ctx.cancellation() raced
// Plain SDK code, no executor. Each attempt logs its observations as
// "<handler> <id> attempt=<n> <step> <outcome>"; the driver compares attempts.
import { appendFileSync } from "node:fs";
const sdk = await import("../../../node_modules/@restatedev/restate-sdk/dist/index.js");
const { service, serve, RestatePromise, TerminalError, rpc, internal } = sdk;
const LOG = process.env.F1_LOG;
const VARIANT = process.env.VARIANT ?? "baseline";
const PORT = Number(process.env.SDK_PORT ?? 19982);
const S_MS = Number(process.env.S_MS ?? 300); // the raced sleep; 300 in the committed spike
const attempts = new Map();
const log = (line) => appendFileSync(LOG, line + "\n");
const busy = (ms) => { const end = Date.now() + ms; while (Date.now() < end); };
const show = (p) => p.then(
  (v) => `resolved:${v === undefined ? "sleep" : JSON.stringify(v)}`,
  (e) => `rejected:${e?.name}:${e?.code}:${e?.message}`);

// The child's effect is a line appended outside the journal, inside ctx.run.
const child = service({
  name: "F1Child",
  handlers: {
    slow: async (ctx, input) => {
      log(`childstart ${input.parent}`);
      await ctx.run("effect", () => { log(`effect ${input.parent}`); });
      await ctx.sleep(4000);
      return "call";
    },
  },
});

const opening = (ctx, kind) => {
  const id = ctx.request().id;
  const n = (attempts.get(id) ?? 0) + 1;
  attempts.set(id, n);
  const tag = `${kind} ${id} attempt=${n}`;
  log(`${tag} start`);
  return { id, n, tag };
};
const closing = (n, tag) => {
  if (n === 1) throw new Error("force a retry so the journal is replayed");
  log(`${tag} end`);
  return "done";
};

// baseline: the committed spike's body, with only the child's input added.
const baseline = (early) => async (ctx) => {
  const { id, n, tag } = opening(ctx, early ? "control" : "main");
  const s = ctx.sleep(S_MS);
  const call = () => ctx.serviceClient(child).slow({ parent: id });
  const first = early ? call() : null;
  await ctx.sleep(1);
  if (n === 1) busy(1500);
  const c = first ?? call();
  log(`${tag} race1 ${await show(RestatePromise.race([s, c]))}`);
  log(`${tag} await2 ${await show(ctx.sleep(50))}`);
  return closing(n, tag);
};

// (b): keyed send; race the sleep with the id, then with the attach.
const optionB = (early) => async (ctx) => {
  const { id, n, tag } = opening(ctx, early ? "control" : "main");
  const s = ctx.sleep(S_MS);
  const send = () => ctx.serviceSendClient(child)
    .slow({ parent: id }, rpc.sendOpts({ idempotencyKey: `${id}:1` })).invocationId;
  const first = early ? send() : null;
  await ctx.sleep(1);
  if (n === 1) busy(1500);
  const idPromise = first ?? send();
  const sleepMember = s.map(() => "sleep");
  let childId = null, attach = null, step = 0;
  for (;;) {
    const members = attach ? [sleepMember, attach] : [sleepMember, idPromise.map(() => "id")];
    const outcome = await show(RestatePromise.race(members));
    log(`${tag} race1.${step++} ${outcome}`);
    if (outcome !== 'resolved:"id"') break;
    childId = await idPromise;
    attach = ctx.attach(childId);
  }
  log(`${tag} await2 ${await show(ctx.sleep(50))}`);
  // What the executor would do on interrupting the awaiting fiber.
  if (!childId) childId = await idPromise.then((v) => v, () => idPromise);
  ctx.cancel(childId);
  log(`${tag} childEnd ${await show(attach ?? ctx.attach(childId))}`);
  return closing(n, tag);
};

// (c): plain call, cancellation as an ordinary last member of each race.
const cancelMember = (ctx) => internal.asInternal(ctx).cancellation()
  .map(() => { throw new TerminalError("explicit cancel", { errorCode: 409 }); });
const optionC = (early) => async (ctx) => {
  const { id, n, tag } = opening(ctx, early ? "control" : "main");
  const s = ctx.sleep(S_MS);
  const call = () => ctx.serviceClient(child).slow({ parent: id });
  const first = early ? call() : null;
  await ctx.sleep(1);
  if (n === 1) busy(1500);
  const c = first ?? call();
  log(`${tag} race1 ${await show(RestatePromise.race([s, c, cancelMember(ctx)]))}`);
  log(`${tag} await2 ${await show(RestatePromise.race([ctx.sleep(50), cancelMember(ctx)]))}`);
  const cancelled = await internal.asInternal(ctx).cancelPreviousCalls();
  log(`${tag} cancelPreviousCalls ${cancelled.length}`);
  log(`${tag} childEnd ${await show(c)}`);
  return closing(n, tag);
};

const bodies = { baseline, b: optionB, c: optionC };
const body = bodies[VARIANT];
const parent = service({
  name: "F1",
  handlers: { main: body(false), control: body(true) },
  options: VARIANT === "c" ? { explicitCancellation: true } : {},
});
serve({ services: [parent, child], port: PORT });
