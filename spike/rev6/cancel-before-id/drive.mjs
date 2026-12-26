const admin = "http://127.0.0.1:19960", ingress = "http://127.0.0.1:19961";
const json = { "content-type": "application/json", accept: "application/json" };
const sleep = (ms) => new Promise((r) => setTimeout(r, ms));
const query = async (sql) => (await (await fetch(`${admin}/query`, {
  method: "POST", headers: json, body: JSON.stringify({ query: sql }) })).json()).rows;
for (const handler of ["main", "control", "main", "control"]) {
  const r = await fetch(`${ingress}/A5/${handler}/send`, { method: "POST", headers: json, body: "null" });
  const id = (await r.json()).invocationId;
  await sleep(100);
  const c = await fetch(`${admin}/invocations/${id}/cancel`, { method: "PATCH" });
  console.log(handler, id, "cancel HTTP", c.status);
  await sleep(6000);
  const st = await query(`SELECT status, retry_count, completion_result, completion_failure, last_failure, pinned_service_protocol_version FROM sys_invocation WHERE id = '${id}'`);
  console.log(handler, id, JSON.stringify(st[0]));
  const j = await query(`SELECT index, entry_type, name, entry_lite_json FROM sys_journal WHERE id = '${id}' ORDER BY index`);
  for (const row of j) console.log("  ", row.index, row.entry_type, row.name ?? "", (row.entry_lite_json ?? "").slice(0, 110));
  if (st[0]?.status !== "completed") {
    const k = await fetch(`${admin}/invocations/${id}/kill`, { method: "PATCH" });
    console.log(handler, id, "kill HTTP", k.status);
  }
}
