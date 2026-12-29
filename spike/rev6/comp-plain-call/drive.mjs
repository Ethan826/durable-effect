// Drives serve.mjs. Pass criteria, written before the first run:
//   X, XS, XE, XC (option on): the parent ends "success"; every cancel sent is a
//   Signal notification and none is lost; the journal has a Call and no send,
//   attach or SendSignal; the child's body and apply each ran once and the child
//   ended "success"; the refund's value reached the handler (except "abandon",
//   where the timeout won first); all attempts agree on their common trace; the
//   run "after" executed once; no error 570.
//   I, IE (option off, the control) must fail that check, by the mechanism: a
//   SendSignal to the child, and no apply.
//   "early" also reports whether the schedule was reached: the second cancel is
//   journaled before the call's invocation id.
import { mkdirSync, readFileSync, writeFileSync } from "node:fs";
import { mismatched } from "./mismatch.mjs";
const { ADMIN_PORT, INGRESS_PORT, LOG, SDK_LOGS, OUT } = process.env;
const N = Number(process.env.N ?? 8);
const admin = `http://127.0.0.1:${ADMIN_PORT}`, ingress = `http://127.0.0.1:${INGRESS_PORT}`;
const headers = { "content-type": "application/json", accept: "application/json" };
const sleep = (ms) => new Promise((r) => setTimeout(r, ms));
const query = async (sql) => (await (await fetch(`${admin}/query`, { method: "POST", headers, body: JSON.stringify({ query: sql }) })).json()).rows;
const lines = (tag) => readFileSync(LOG, "utf8").split("\n").filter(Boolean).map((l) => JSON.parse(l)).filter((l) => l.tag === tag);
const until = async (test, ms) => { const end = Date.now() + ms; for (;;) { const v = await test(); if (v) return v; if (Date.now() > end) return null; await sleep(60); } };
const maxCancels = (tag) => { const by = {}; for (const l of lines(tag)) if (l.ev && /cancel/.test(l.ev)) by[l.attempt] = (by[l.attempt] ?? 0) + 1; return Math.max(0, ...Object.values(by)); };
mkdirSync(`${OUT}/journals`, { recursive: true });

const one = async (svc, variant, i) => {
  const tag = `${svc}-${variant}-${i}`, hold = { early: 2500, abandon: 3000 }[variant] ?? 3500, extra = variant === "abandon" ? 1 : 2;
  const id = (await (await fetch(`${ingress}/${svc}/saga/send`, { method: "POST", headers, body: JSON.stringify({ tag, variant, hold, wanted: extra }) })).json()).invocationId;
  const codes = [];
  const cancel = async () => codes.push((await fetch(`${admin}/invocations/${id}/cancel`, { method: "PATCH" })).status);
  await sleep(400);
  await cancel();
  await until(() => lines(tag).some((l) => l.note === (variant === "early" ? "blocking" : "comp issued")), 5000);
  if (variant !== "early") await sleep(250);
  for (let k = 0; k < extra; k += 1) {
    await cancel();
    await until(() => maxCancels(tag) >= k + 2, 4000); // the first signal counts as one
    await sleep(250);
  }
  const done = await until(async () => (await query(`SELECT status, completion_result, completion_failure FROM sys_invocation WHERE id = '${id}' AND status = 'completed'`))[0], 15000);
  if (!done) await fetch(`${admin}/invocations/${id}/kill`, { method: "PATCH" });
  await until(async () => (await query(`SELECT status FROM sys_invocation WHERE invoked_by_id = '${id}'`)).every((k) => k.status === "completed"), 8000);
  const journal = await query(`SELECT index, entry_type, name, entry_lite_json FROM sys_journal WHERE id = '${id}' ORDER BY index`);
  writeFileSync(`${OUT}/journals/${tag}.jsonl`, journal.map((r) => JSON.stringify(r)).join("\n") + "\n");
  const kids = await query(`SELECT target, completion_result, completion_failure FROM sys_invocation WHERE invoked_by_id = '${id}'`);
  const count = (re) => journal.filter((r) => re.test(r.entry_type)).length;
  const traces = Object.values(lines(tag).filter((l) => l.ev).reduce((m, l) => ({ ...m, [l.attempt]: [...(m[l.attempt] ?? []), l.ev] }), {}));
  const longest = traces.reduce((a, b) => (b.length > a.length ? b : a), []);
  const agree = traces.every((t) => t.every((e, k) => e === longest[k]));
  const child = (what) => lines(tag).filter((l) => l.child === what).length;
  const e570 = SDK_LOGS.split(",").some((f) => mismatched(readFileSync(f, "utf8")).has(id));
  const signals = journal.filter((r) => /Notification: Signal/.test(r.entry_type)).map((r) => r.index);
  const callId = journal.find((r) => /CallInvocationId/i.test(r.entry_type))?.index;
  const ok202 = codes.filter((c) => c === 202).length;
  const checks = {
    parentSuccess: done?.completion_result === "success",
    allCancelsAccepted: ok202 === extra + 1,
    allCancelsJournaled: signals.length === ok202,
    allCancelsSeen: longest.filter((e) => /cancel/.test(e)).length === ok202,
    plainCallOnly: count(/Command: Call/) === 1 && count(/OneWayCall|Attach/) === 0,
    noSendSignal: count(/SendSignal/) === 0,
    childOnce: kids.length === 1 && child("body") === 1 && child("apply") === 1 && kids[0].completion_result === "success",
    resultDelivered: variant === "abandon" ? longest.some((e) => e.startsWith("timeout")) : longest.includes(`comp resolved:refunded ${tag}`),
    attemptsAgree: agree && traces.length >= ({ retryMid: 3, crash: 3 }[variant] ?? 2),
    afterOnce: lines(tag).filter((l) => l.effect === "after").length === 1,
    no570: !e570,
  };
  return { svc, variant, tag, codes, ended: done?.completion_failure ?? done?.completion_result ?? "not completed", attempts: traces.length, failed: Object.keys(checks).filter((k) => !checks[k]), longest,
    reached: variant === "early" ? signals.length >= 2 && callId !== undefined && signals[1] < callId : undefined,
    mechanism: count(/SendSignal/) >= 1 && child("apply") === 0, kids: kids.map((k) => k.completion_failure ?? k.completion_result) };
};
const many = (svc, variant, n) => Promise.all(Array.from({ length: n }, (_, i) => one(svc, variant, i)));
const serial = async (jobs) => { const out = []; for (const [s, v, i] of jobs) out.push(await one(s, v, i)); return out; };
const t0 = Date.now(), C = Math.max(1, Math.ceil(N / 2));
const early = Array.from({ length: N }, (_, i) => ["XE", "early", i]), earlyControl = Array.from({ length: C }, (_, i) => ["IE", "early", i]);
const results = (await Promise.all([
  many("X", "retryEnd", N), many("X", "retryMid", N), many("X", "abandon", N), many("XS", "suspend", N),
  many("I", "retryEnd", C), many("I", "retryMid", C), serial(early), serial(earlyControl),
  serial(Array.from({ length: N }, (_, i) => ["XC", "crash", i])),
])).flat();
writeFileSync(`${OUT}/results.jsonl`, results.map((r) => JSON.stringify(r)).join("\n") + "\n");
let bad = 0;
for (const key of [...new Set(results.map((r) => `${r.svc}/${r.variant}`))]) {
  const rs = results.filter((r) => `${r.svc}/${r.variant}` === key), pass = rs.filter((r) => r.failed.length === 0).length;
  const isControl = key.startsWith("I"), ok = isControl ? pass === 0 && rs.every((r) => r.mechanism) : pass === rs.length;
  if (!ok) bad += 1;
  const why = {}; for (const r of rs) for (const f of r.failed) why[f] = (why[f] ?? 0) + 1;
  console.log(`${ok ? "OK  " : "BAD "} ${isControl ? "control" : "claim  "} ${key}: ${pass}/${rs.length} pass; attempts ${[...new Set(rs.map((r) => r.attempts))]}; failed checks ${JSON.stringify(why)}${key.includes("early") ? `; schedule reached ${rs.filter((r) => r.reached).length}/${rs.length}` : ""}`);
  console.log(`       e.g. ${JSON.stringify(rs[0].longest)} child ${rs[0].kids}; parent ${rs[0].ended}; HTTP ${rs[0].codes}`);
}
console.log(`${results.length} invocations in ${Math.round((Date.now() - t0) / 1000)} s`);
process.exit(bad ? 1 : 0);
