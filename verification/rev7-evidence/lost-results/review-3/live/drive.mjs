import { readFileSync } from "node:fs"
const A = "http://127.0.0.1:20980", I = "http://127.0.0.1:20981", { LOG } = process.env, wait = (ms) => new Promise((r) => setTimeout(r, ms))
const json = { "content-type": "application/json", accept: "application/json" }
const cases = ["ackWait", "noAck", "noWait", "abort", "cancelCall", "fingerprint", "retryPoll", "retryGate"], ids = {}
const reg = async (port) => { const r = await fetch(`${A}/deployments`, { method: "POST", headers: json, body: JSON.stringify({ uri: `http://127.0.0.1:${port}` }) }); console.log("register", port, r.status) }
const status = async (id) => { const j = await (await fetch(`${A}/query`, { method: "POST", headers: json, body: JSON.stringify({ query: `select status, completion_result, last_failure, last_failure_error_code from sys_invocation where id='${id}'` }) })).json(); const x = (j.rows ?? j)[0] ?? {}; return `${x.status} ${x.completion_result ?? ""} ${x.last_failure_error_code ?? ""} ${(x.last_failure ?? "").slice(0, 700).replaceAll("\n", " ")}` }
const show = async (title) => { console.log(`\n== ${title}`); const rows = readFileSync(LOG, "utf8").trim().split("\n").map((l) => JSON.parse(l))
  for (const t of cases) { const m = rows.filter((r) => r.tag === t), ex = {}; m.filter((r) => r.exec).forEach((r) => { ex[r.exec] = (ex[r.exec] ?? 0) + 1 }); console.log(t.padEnd(12), `attempts v1=${m.filter((r) => r.attempt && r.V === "1").length} v2=${m.filter((r) => r.attempt && r.V === "2").length} exec=${JSON.stringify(ex)} got=${m.filter((r) => r.got).map((r) => r.got).join("|")} :: ${await status(ids[t])}`) } }
await reg(20982)
for (const c of cases) ids[c] = (await (await fetch(`${I}/T/go/send`, { method: "POST", headers: json, body: JSON.stringify({ c, tag: c }) })).json()).invocationId
await wait(14000); await show("deployment 1, no onResultLost, after its retries")
await reg(20984)
for (const c of cases) { const r = await fetch(`${A}/invocations/${ids[c]}/resume?deployment=latest`, { method: "PATCH" }); if (!r.ok) console.log("resume", c, r.status, (await r.text()).slice(0, 200)) }
await wait(9000); await show("resumed on deployment 2, which adds onResultLost")
