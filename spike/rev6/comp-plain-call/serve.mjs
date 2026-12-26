// Question: with explicitCancellation on, can a compensation be a PLAIN
// request-response call, and survive later cancel signals? (#106, C27 to C29)
// Service names: X* has the option on; I* is the same handler with it off (the
// control). The handler keeps one race, as the executor does: its pending
// members plus a fresh cancellation() after each signal.
import { appendFileSync, existsSync, writeFileSync } from "node:fs";
const sdk = await import("../../node_modules/@restatedev/restate-sdk/dist/index.js");
const { service, serve, RestatePromise, internal } = sdk;
const { LOG, SDK_PORT, ROLE } = process.env;
const log = (o) => appendFileSync(LOG, JSON.stringify({ at: Date.now(), ...o }) + "\n");
const attempts = new Map();
const busy = (ms) => { const end = Date.now() + ms; while (Date.now() < end); };

const refund = service({
  name: "Refund",
  handlers: {
    refund: async (ctx, { tag, hold }) => {
      await ctx.run("body", () => log({ tag, child: "body" }));
      await ctx.sleep(hold);
      await ctx.run("apply", () => log({ tag, child: "apply" }));
      return `refunded ${tag}`;
    },
  },
});

const saga = (explicit) => async (ctx, { tag, variant, hold, wanted }) => {
  const id = ctx.request().id, count = (attempts.get(id) ?? 0) + 1;
  const attempt = `${process.pid}.${count}`;
  attempts.set(id, count);
  const trace = (ev) => log({ tag, attempt, ev });
  // A marker file, so that "once" survives a crash of this process.
  const once = (key) => { const f = `${LOG}.${tag}.${key}`; if (existsSync(f)) return false; writeFileSync(f, ""); return true; };
  const member = (name, p) => p.map((v, f) => ({ name, out: f ? `rejected:${f.code}:${f.message}` : `resolved:${v ?? "void"}` }));
  const next = async (members) => {
    const all = explicit ? [...members, member("cancel", internal.asInternal(ctx).cancellation())] : members;
    try { return await RestatePromise.race(all); }
    catch (e) { if (e?.name === "CancelledError") return { name: "cancel", out: "CancelledError" }; throw e; }
  };
  const first = await next([member("long", ctx.sleep(60000))]);
  trace(`first ${first.name}`);
  let members = [];
  if (variant === "early") {
    members.push(member("s1", ctx.sleep(500)));
    log({ tag, attempt, note: "blocking" });
    if (once("block")) busy(1300);
  }
  members.push(member("comp", ctx.serviceClient(refund).refund({ tag, hold })));
  if (variant === "abandon") members.push(member("timeout", ctx.sleep(1200)));
  log({ tag, attempt, note: "comp issued" });
  for (let cancels = 0; ;) {
    const won = await next(members);
    trace(`${won.name} ${won.out}`);
    if (won.name === "cancel") {
      cancels += 1;
      if (variant === "retryMid" && cancels === 1 && once("mid")) throw new Error("forced retry, mid");
      if (variant === "crash" && cancels === 1 && once("crash")) process.kill(process.pid, "SIGKILL");
      if (cancels > wanted + 3) break;
      continue;
    }
    if (won.name === "comp" || won.name === "timeout") break;
    members = members.slice(1); // s1 is the only other member, and it is first
  }
  await ctx.run("after", () => log({ tag, effect: "after" }));
  trace("end");
  if (variant !== "suspend" && once("end")) throw new Error("forced retry, end");
  return "done";
};

const make = (name, explicit, extra = {}) =>
  service({ name, handlers: { saga: saga(explicit) }, options: { ...(explicit ? { explicitCancellation: true } : {}), ...extra } });
const services = ROLE === "early"
  ? [make("XE", true)]
  : ROLE === "earlyControl" ? [make("IE", false)]
  : ROLE === "crash" ? [make("XC", true)]
  : [refund, make("X", true), make("I", false), make("XS", true, { inactivityTimeout: 1000 })];
serve({ services, port: Number(SDK_PORT) });
