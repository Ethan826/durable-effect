// Reads $1/rows.jsonl and $1/handler.log and prints the result table.
import { readFileSync } from "node:fs";
const dir = process.argv[2];
const rows = readFileSync(`${dir}/rows.jsonl`, "utf8").trim().split("\n").map((l) => JSON.parse(l));
const logLines = readFileSync(`${dir}/handler.log`, "utf8").split("\n");
const sdkLog = readFileSync(`${dir}/sdk.log`, "utf8");
const count = (list) => { const m = {}; for (const x of list) m[x] = (m[x] ?? 0) + 1; return JSON.stringify(m); };
for (const row of rows) {
  const mine = logLines.filter((l) => l.includes(row.id));
  row.effects = mine.filter((l) => l === `effect ${row.id}`).length;
  row.childStarts = mine.filter((l) => l === `childstart ${row.id}`).length;
  const traces = {};
  for (const l of mine) {
    const m = l.match(/attempt=(\d+) (.*)$/);
    if (!m || m[2] === "start" || m[2] === "end") continue;
    (traces[m[1]] ??= []).push(m[2]);
  }
  row.attempts = mine.filter((l) => / attempt=\d+ start$/.test(l)).length;
  row.ended = mine.some((l) => / end$/.test(l));
  const live = (traces[1] ?? []).join(" | ");
  const replays = Object.keys(traces).filter((k) => k !== "1").map((k) => traces[k].join(" | "));
  const replayAttempts = row.attempts - 1;
  // Agreement: every replay attempt logged the same observations as attempt 1.
  row.agree = replayAttempts > 0 && replays.length === replayAttempts && replays.every((t) => t === live);
  row.live = live; row.replay = replays[replays.length - 1] ?? "(none)";
  row.sdk570 = sdkLog.split(/\n(?=\[restate\])/).some((e) => e.includes(`[${row.id}]`) && e.includes("(570)"));
}
const line = (label, set) => console.log(`| ${label} | ${set.length} | ${set.filter((r) => r.saw570 || r.sdk570).length} | ${count(set.map((r) => r.final))} | ${count(set.map((r) => r.attempts))} | ${count(set.map((r) => r.effects))} | ${set.filter((r) => r.agree).length}/${set.length} |`);
console.log("| group | invocations | 570 seen | final status | attempts | effect count | live = replay |");
console.log("|---|---|---|---|---|---|---|");
const mains = rows.filter((r) => r.handler === "main");
line("main, hazard (cancel < s < id)", mains.filter((r) => r.hazard));
line("main, cancel < id, s first", mains.filter((r) => r.cancelBeforeId && !r.hazard));
line("main, id < cancel", mains.filter((r) => !r.cancelBeforeId));
line("control (id < cancel)", rows.filter((r) => r.handler === "control"));
const controlsBad = rows.filter((r) => r.handler === "control" && r.cancelBeforeId);
console.log(`\ncontrols with cancel before id: ${controlsBad.length}`);
console.log("\ntraces (live => last replay), by group:");
const groups = {};
for (const r of rows) {
  const key = `${r.handler}${r.hazard ? " hazard" : r.cancelBeforeId ? " cancel<id" : ""} :: ${r.live}  =>  ${r.replay}`;
  groups[key] = (groups[key] ?? 0) + 1;
}
for (const [k, v] of Object.entries(groups)) console.log(`  ${v} x ${k}`);
console.log("\njournal shapes:");
const shapes = {};
for (const r of rows) { const k = `${r.handler}: ${r.journal.map((j) => j.replace(/^\d+ /, "").replace("Notification: ", "N:").replace("Command: ", "C:")).join(", ")}`; shapes[k] = (shapes[k] ?? 0) + 1; }
for (const [k, v] of Object.entries(shapes)) console.log(`  ${v} x ${k}`);
