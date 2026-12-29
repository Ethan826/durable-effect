// A5 (env audit F-1): does a cancel signal get overtaken by a later result
// when a tracked call's invocation id has not arrived? Plain SDK code.
import { appendFileSync } from "node:fs";
const sdk = await import(`${process.env.SDK_DIR}/dist/index.js`);
const { service, serve, RestatePromise } = sdk;
const LOG = process.env.A5_LOG;
const attempts = new Map();
const log = (line) => appendFileSync(LOG, line + "\n");
const busy = (ms) => { const end = Date.now() + ms; while (Date.now() < end); };
const show = (p) => p.then(
  (v) => `resolved:${v === undefined ? "sleep" : v}`,
  (e) => `rejected:${e?.name}:${e?.code}:${e?.message}`);

const child = service({
  name: "A5Child",
  handlers: { slow: async (ctx) => { await ctx.sleep(4000); return "call"; } },
});

const body = (callBeforeBlock) => async (ctx) => {
  const id = ctx.request().id;
  const n = (attempts.get(id) ?? 0) + 1;
  attempts.set(id, n);
  const tag = `${callBeforeBlock ? "control" : "main"} ${id} attempt=${n}`;
  log(`${tag} start`);
  const s = ctx.sleep(300);
  const early = callBeforeBlock ? ctx.serviceClient(child).slow() : null;
  await ctx.sleep(1);
  if (n === 1) busy(1500);
  const c = early ?? ctx.serviceClient(child).slow();
  log(`${tag} race1 ${await show(RestatePromise.race([s, c]))}`);
  log(`${tag} await2 ${await show(ctx.sleep(50))}`);
  if (n === 1) throw new Error("force a retry so the journal is replayed");
  log(`${tag} end`);
  return "done";
};

const parent = service({
  name: "A5",
  handlers: { main: body(false), control: body(true) },
});
serve({ services: [parent, child], port: 19962 });
