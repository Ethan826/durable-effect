import { readFileSync } from "node:fs"
const A = "http://127.0.0.1:20980", I = "http://127.0.0.1:20981", { LOG } = process.env, wait = (n) => new Promise((r) => setTimeout(r, n)), json = { "content-type": "application/json", accept: "application/json" }
const cases = ["now", "hop10", "hop40", "hop40macro", "big", "terminal", "idle", "pastAbort", "limitDrop", "limitGive", "count"], ids = {}
const reg = async (port) => { const r = await fetch(`${A}/deployments`, { method: "POST", headers: json, body: JSON.stringify({ uri: `http://127.0.0.1:${port}` }) }); console.log("register", port, r.status) }
const status = async (id) => { const j = await (await fetch(`${A}/query`, { method: "POST", headers: json, body: JSON.stringify({ query: `select status, completion_result, last_failure from sys_invocation where id='${id}'` }) })).json(), x = (j.rows ?? j)[0] ?? {}; return `${x.status} ${x.completion_result ?? ""} ${(x.last_failure ?? "").slice(0, 160).replaceAll("\n", " ")}` }
const rows = () => readFileSync(LOG, "utf8").trim().split("\n").map((l) => JSON.parse(l))
const show = async (title, list) => { console.log(`\n== ${title}`); for (const t of list) { const m = rows().filter((r) => r.tag === t), ex = {}; m.filter((r) => r.exec).forEach((r) => { ex[`${r.exec}.v${r.V}`] = (ex[`${r.exec}.v${r.V}`] ?? 0) + 1 }); const at = m.filter((r) => r.attempt), gaps = at.slice(1).map((r, i) => ((r.t - at[i].t) / 1000).toFixed(1)); console.log(t.padEnd(11), `attempts=${at.length} exec=${JSON.stringify(ex)} got=${m.filter((r) => r.got).map((r) => r.got).join("|")} gaps=${gaps.join(",")} :: ${await status(ids[t])}`) } }
await reg(20982); const send = async (h, c) => { const r = await fetch(`${I}/T/${h}/send`, { method: "POST", headers: json, body: JSON.stringify({ c, tag: c }) }); ids[c] = (await r.json()).invocationId }
for (const c of cases) await send("go", c); await send("hang", "hang")
await wait(22000); await show("deployment 1: violation, B3's closing", cases); await show("held open with nothing pending", ["hang"])
await reg(20984)
for (const c of cases) { const r = await fetch(`${A}/invocations/${ids[c]}/resume?deployment=latest`, { method: "PATCH" }); if (!r.ok) console.log("resume", c, r.status, (await r.text()).slice(0, 160)) }
await wait(18000); await show("resumed on deployment 2 (onResultLost added)", cases); await show("held open with nothing pending, 40 s", ["hang"])
