import { readFileSync, writeFileSync } from "node:fs"
const A = "http://127.0.0.1:20970", I = "http://127.0.0.1:20971", { LOG, FLAG } = process.env
const wait = (ms) => new Promise((r) => setTimeout(r, ms))
const L = Number(process.env.LIMIT)
const sizes = [L + 1, L, L - 1, L - 8, L - 16, L - 32, L - 64, L - 256]
const jobs = [["bigint"], ["metaNumber"], ["metaString"], ["bigMessage"], ...sizes.map((n) => ["bytes", n]), ["many", 1], ["many", 4], ["nan"], ["forged"], ["forgedRetryable"], ["forgedCall"], ["lostPause"], ["fixNoFinalizer"], ["fixFinalizer"]]
const ids = {}
for (const [c, n] of jobs) { const tag = n === undefined ? c : `${c}:${c === "bytes" ? "limit" + (n - L >= 0 ? "+" : "") + (n - L) : n}`
  const r = await fetch(`${I}/T/go/send`, { method: "POST", headers: { "content-type": "application/json" }, body: JSON.stringify({ c, tag, n }) }); ids[tag] = (await r.json()).invocationId }
const status = async (id) => { const r = await fetch(`${A}/query`, { method: "POST", headers: { "content-type": "application/json", accept: "application/json" }, body: JSON.stringify({ query: `select status, completion_result, last_failure, last_failure_error_code from sys_invocation where id='${id}'` }) }); const j = await r.json(); const x = (j.rows ?? j)[0] ?? {}; return `${x.status ?? "?"} ${x.completion_result ?? ""} ${x.last_failure_error_code ?? ""} ${(x.last_failure ?? "").slice(0, 110).replaceAll("\n", " ")}` }
const show = async (title, tags) => { console.log(`\n== ${title}`); const rows = readFileSync(LOG, "utf8").trim().split("\n").map((l) => JSON.parse(l))
  for (const t of tags) { const m = rows.filter((r) => r.tag === t); const ex = {}; m.filter((r) => r.exec).forEach((r) => { ex[r.exec] = (ex[r.exec] ?? 0) + 1 }); const got = [...new Set(m.filter((r) => r.got).map((r) => `${r.got}${r.v !== undefined ? "=" + JSON.stringify(r.v) : ""}`))]
    console.log(`${t.padEnd(18)} attempts=${m.filter((r) => r.attempt).length} exec=${JSON.stringify(ex)} got=${got.join("|")} done=${m.some((r) => r.done)} :: ${await status(ids[t])}`) } }
await wait(12000); await show("after 12 s", Object.keys(ids))
const op = async (t, what) => { const r = await fetch(`${A}/invocations/${ids[t]}/${what}`, { method: "PATCH" }); console.log(`${what} ${t}: ${r.status} ${(await r.text()).slice(0, 160)}`) }
await op("lostPause", "resume"); await wait(3000); await show("lostPause after resume", ["lostPause"])
await op("lostPause", "cancel"); await wait(4000); await show("lostPause after cancel", ["lostPause"])
writeFileSync(FLAG, "")
for (const t of ["fixNoFinalizer", "fixFinalizer"]) await op(t, "resume")
await wait(4000); await show("handler changed to catch and refund, then resume", ["fixNoFinalizer", "fixFinalizer"])
await op("lostPause", "kill"); await wait(1000); await show("lostPause after kill", ["lostPause"])
