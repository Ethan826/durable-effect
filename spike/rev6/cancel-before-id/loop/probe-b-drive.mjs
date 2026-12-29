// Drives probe-b-serve.mjs: retention matrix, then the two 404s side by side.
const admin = `http://127.0.0.1:${process.env.ADMIN_PORT}`, ingress = `http://127.0.0.1:${process.env.INGRESS_PORT}`;
const json = { "content-type": "application/json", accept: "application/json" };
const query = async (sql) => (await (await fetch(`${admin}/query`, { method: "POST", headers: json, body: JSON.stringify({ query: sql }) })).json()).rows;
const go = async (target, handler, wait) => {
  const label = `${target}.${handler} wait=${wait}`;
  const r = await fetch(`${ingress}/P/go`, { method: "POST", headers: json, body: JSON.stringify({ target, handler, wait, label }) });
  const body = await r.json();
  const row = (await query(`SELECT status, completion_result, completion_failure, completion_retention FROM sys_invocation WHERE id = '${body.childId}'`))[0];
  const viaIngress = await fetch(`${ingress}/restate/invocation/${body.childId}/attach`, { headers: json });
  const ingressBody = await viaIngress.text();
  const res = body.result;
  console.log(`${label}: attach ${res.outcome === "resolved" ? `resolved ${JSON.stringify(res.value)}` : `rejected ${res.name}:${res.code}:${res.message}`}; child row ${row ? JSON.stringify(row) : "ABSENT"}; ingress attach HTTP ${viaIngress.status} ${ingressBody.slice(0, 120)}`);
  return res;
};
for (const name of ["T0", "T1", "TD"]) {
  const svc = await (await fetch(`${admin}/services/${name}`)).json();
  console.log(`service ${name}: idempotency_retention ${svc.idempotency_retention}, journal_retention ${svc.journal_retention}`);
}
console.log(`cleanup interval: ${process.env.RESTATE_WORKER__CLEANUP_INTERVAL ?? "default (1h)"}`);
console.log("\n== retention matrix");
for (const [t, w] of [["T0", 0], ["T0", 0], ["T0", 3000], ["T1", 0], ["T1", 500], ["T1", 3000], ["T1", 5000], ["TD", 3000]]) await go(t, "fast", w);
console.log("\n== 404 side by side");
const purged = await go("T1", "fast", 5000);
const own = await go("TD", "own404", 0);
const ownPurged = await go("T1", "own404", 5000);
const ownMeta = await go("TD", "own404meta", 0);
const strip = (r) => JSON.stringify(r);
console.log("purged attach    :", strip(purged));
console.log("child's own 404  :", strip(own));
console.log("own 404, purged  :", strip(ownPurged));
console.log("own 404 +metadata:", strip(ownMeta));
console.log(`\nIDENTICAL purged vs own404 (every logged field): ${strip(purged) === strip(own)}`);
