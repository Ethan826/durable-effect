// Drives probe-c-serve.mjs. Each case: send, cancel at the listed offsets, wait, print result, journal and children.
const admin = `http://127.0.0.1:${process.env.ADMIN_PORT}`, ingress = `http://127.0.0.1:${process.env.INGRESS_PORT}`;
const json = { "content-type": "application/json", accept: "application/json" };
const sleep = (ms) => new Promise((r) => setTimeout(r, ms));
const query = async (sql) => (await (await fetch(`${admin}/query`, { method: "POST", headers: json, body: JSON.stringify({ query: sql }) })).json()).rows;
const one = async (svc, handler, cancelsAt, waitMs) => {
  const id = (await (await fetch(`${ingress}/${svc}/${handler}/send`, { method: "POST", headers: json, body: "null" })).json()).invocationId;
  const t0 = Date.now(); const codes = [];
  for (const at of cancelsAt) { await sleep(Math.max(0, at - (Date.now() - t0))); codes.push((await fetch(`${admin}/invocations/${id}/cancel`, { method: "PATCH" })).status); }
  let st;
  for (let i = 0; i < waitMs / 250; i++) { await sleep(250); st = (await query(`SELECT status, completion_result, completion_failure FROM sys_invocation WHERE id = '${id}'`))[0]; if (st?.status === "completed") break; }
  const out = await fetch(`${ingress}/restate/invocation/${id}/output`, { headers: json });
  console.log(`\n-- ${svc}/${handler} cancels at ${JSON.stringify(cancelsAt)} ms (HTTP ${codes}); took ${Date.now() - t0} ms; ${JSON.stringify(st)}`);
  console.log(`   output HTTP ${out.status}: ${(await out.text()).slice(0, 500)}`);
  const j = await query(`SELECT index, entry_type, name FROM sys_journal WHERE id = '${id}' ORDER BY index`);
  console.log(`   journal: ${j.map((r) => `${r.index} ${r.entry_type.replace("Notification: ", "N:").replace("Command: ", "C:")}${r.name ? `(${r.name})` : ""}`).join(", ")}`);
  const kids = await query(`SELECT id, target, status, completion_result, completion_failure FROM sys_invocation WHERE invoked_by_id = '${id}'`);
  for (const k of kids) console.log(`   child ${k.target} ${k.status} ${k.completion_result ?? ""} ${k.completion_failure ?? ""}`);
  if (st?.status !== "completed") console.log(`   kill HTTP ${(await fetch(`${admin}/invocations/${id}/kill`, { method: "PATCH" })).status}`);
};
for (const svc of ["X", "I"]) {
  await one(svc, "ignore", [300], 6000);
  await one(svc, "burst", [200, 500], 6000);
  await one(svc, "previous", [1000], 9000);
  await one(svc, "member", [300], 5000);
}
await one("X", "member", [], 5000);
