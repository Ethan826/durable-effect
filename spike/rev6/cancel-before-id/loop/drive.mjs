// Drives the F-1 schedule until the hazard is reached TARGET times (or MAX
// invocations of "main"), with a control after every third main. Writes one
// JSON line per invocation to $OUT/rows.jsonl and a summary to stdout.
import { appendFileSync, readFileSync } from "node:fs";
const admin = `http://127.0.0.1:${process.env.ADMIN_PORT}`;
const ingress = `http://127.0.0.1:${process.env.INGRESS_PORT}`;
const OUT = process.env.OUT, TARGET = Number(process.env.TARGET ?? 22), MAX = Number(process.env.MAX ?? 150);
const json = { "content-type": "application/json", accept: "application/json" };
const sleep = (ms) => new Promise((r) => setTimeout(r, ms));
const query = async (sql) => (await (await fetch(`${admin}/query`, {
  method: "POST", headers: json, body: JSON.stringify({ query: sql }) })).json()).rows;
const indexOf = (journal, test) => { const row = journal.find(test); return row ? row.index : null; };
const lite = (row) => row.entry_lite_json ?? "";

const classify = (journal) => {
  const signal = indexOf(journal, (r) => r.entry_type === "Notification: Signal");
  const callId = indexOf(journal, (r) => r.entry_type === "Notification: CallInvocationId");
  // s is the first Sleep command; its completion id is in the command's json.
  const sCommand = journal.find((r) => r.entry_type === "Command: Sleep");
  const sCompletion = sCommand ? JSON.parse(lite(sCommand)).Command.Sleep.completion_id : null;
  const sDone = indexOf(journal, (r) => r.entry_type === "Notification: Sleep" &&
    JSON.parse(lite(r)).Notification.id.CompletionId === sCompletion);
  const cancelBeforeId = signal !== null && callId !== null && signal < callId;
  const hazard = cancelBeforeId && sDone !== null && signal < sDone && sDone < callId;
  return { signal, sDone, callId, cancelBeforeId, hazard };
};

const DELAYS = (process.env.CANCEL_DELAYS ?? "100").split(",").map(Number);
const HANDLER_LOG = `${OUT}/handler.log`, SDK_LOG = `${OUT}/sdk.log`;
const attemptsOf = (id) => readFileSync(HANDLER_LOG, "utf8").split("\n").filter((l) => l.includes(id) && / attempt=\d+ start$/.test(l)).length;
// One sdk.log entry runs from a "[restate]" line to the next; 570 is in the body.
const sdk570 = (id) => readFileSync(SDK_LOG, "utf8").split(/\n(?=\[restate\])/).filter((e) => e.includes(`[${id}]`) && e.includes("(570)")).length;
let mainCount = 0;
const one = async (handler, seq) => {
  // Controls keep the committed spike's 100 ms; mains cycle through CANCEL_DELAYS.
  const delay = handler === "control" ? 100 : DELAYS[mainCount++ % DELAYS.length];
  const r = await fetch(`${ingress}/F1/${handler}/send`, { method: "POST", headers: json, body: "null" });
  const id = (await r.json()).invocationId;
  const sent = Date.now();
  await sleep(delay);
  const cancelHttp = (await fetch(`${admin}/invocations/${id}/cancel`, { method: "PATCH" })).status;
  const cancelMs = Date.now() - sent;
  let state = null, statuses = new Set();
  const started = Date.now();
  for (;;) {
    await sleep(250);
    state = (await query(`SELECT * FROM sys_invocation WHERE id = '${id}'`))[0];
    statuses.add(state?.status);
    if (state?.status === "completed") break;
    if (attemptsOf(id) >= 4) break;
    if (Date.now() - started > 20000) break;
  }
  const journal = await query(`SELECT index, entry_type, name, entry_lite_json FROM sys_journal WHERE id = '${id}' ORDER BY index`);
  let final = state?.status === "completed" ? `completed:${state.completion_result}` : `stuck:${state?.status}`;
  let killHttp = null;
  if (state?.status !== "completed") killHttp = (await fetch(`${admin}/invocations/${id}/kill`, { method: "PATCH" })).status;
  const count570 = sdk570(id), saw570 = count570 > 0;
  const row = { seq, handler, id, delay, cancelMs, cancelHttp, ...classify(journal), saw570, count570, statuses: [...statuses],
    retryCount: state?.retry_count ?? 0, attemptsAtStop: attemptsOf(id), final, stuckState: state?.status === "completed" ? null : state, completionFailure: state?.completion_failure ?? null,
    lastFailure: (state?.last_failure ?? "").slice(0, 300), killHttp,
    journal: journal.map((j) => `${j.index} ${j.entry_type}${j.name ? " " + j.name : ""}`) };
  appendFileSync(`${OUT}/rows.jsonl`, JSON.stringify(row) + "\n");
  console.log(seq, handler, id, `sig=${row.signal} s=${row.sDone} id=${row.callId}`, row.hazard ? "HAZARD" : row.cancelBeforeId ? "cancel<id" : "-", saw570 ? `570x${count570}` : "", final, `attempts=${row.attemptsAtStop} delay=${delay} cancelMs=${cancelMs}`);
  return row;
};

let hazards = 0, mains = 0, seq = 0;
while (hazards < TARGET && mains < MAX) {
  for (let k = 0; k < 3 && hazards < TARGET && mains < MAX; k++) {
    mains++;
    if ((await one("main", seq++)).hazard) hazards++;
  }
  await one("control", seq++);
}
await sleep(5500); // let the last children finish or die before the log is read
console.log(`done: mains=${mains} hazards=${hazards}`);
