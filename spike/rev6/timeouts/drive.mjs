// Lowers some services' timeouts through the admin API, before or during
// their invocations, and counts how often each invocation's step ran.
import { readFileSync } from "node:fs";

const admin = "http://127.0.0.1:19980";
const ingress = "http://127.0.0.1:19981";
const N = Number(process.env.N ?? 5);
const pause = (ms) => new Promise((resolve) => setTimeout(resolve, ms));
const post = (url, body, method = "POST") => fetch(url, {
  method, headers: { "Content-Type": "application/json" },
  body: JSON.stringify(body)
});
const lower = async (name) => {
  const reply = await post(`${admin}/services/${name}`,
    { inactivity_timeout: "300ms", abort_timeout: "300ms" }, "PATCH");
  if (reply.status !== 200) throw new Error(`PATCH ${name}: ${reply.status}`);
  const now = await (await fetch(`${admin}/services/${name}`)).json();
  if (now.inactivity_timeout !== "300ms") throw new Error(`${name} not lowered`);
};

// expected "once": every invocation finishes and its step ran one time.
// expected "again": none finishes in the window and each step ran again.
const cases = [
  ["ServiceControl", "once"], ["ServicePatched", "again"],
  ["HandlerPatched", "once"], ["HandlerShort", "again"],
  ["InflightControl", "once"], ["InflightService", "again"],
  ["InflightHandler", "once"]
];
await lower("ServicePatched");
await lower("HandlerPatched");
await pause(1000);
const ids = [...Array(N).keys()];
const call = (name, id) =>
  fetch(`${ingress}/${name}/go`, {
    method: "POST", body: JSON.stringify(`${name}-${id}`),
    headers: { "Content-Type": "application/json" },
    signal: AbortSignal.timeout(9000)
  }).then((reply) => reply.status === 200, () => false);
const running = cases.map(([name]) =>
  Promise.all(ids.map((id) => call(name, id))));
await pause(500);
const early = readFileSync(process.env.LOG, "utf8").split("\n");
await lower("InflightService");
await lower("InflightHandler");
const finished = await Promise.all(running);
const log = readFileSync(process.env.LOG, "utf8").split("\n");
const count = (lines, line) => lines.filter((each) => each === line).length;

const judge = ([name, expected], index) => {
  const steps = ids.map((id) => count(log, `${name}-${id} step`));
  const done = finished[index].filter(Boolean).length;
  // An in-flight case counts only if its first attempt began before the
  // change and its step had not.
  const inflight = !name.startsWith("Inflight") || ids.every((id) =>
    count(early, `${name}-${id} attempt1`) === 1 &&
    count(early, `${name}-${id} step`) === 0);
  const ok = inflight && (expected === "once"
    ? done === N && steps.every((n) => n === 1)
    : done === 0 && steps.every((n) => n > 1));
  console.log(`${ok ? "PASS" : "FAIL"} ${name}: expected ${expected}; ` +
    `finished ${done} of ${N}; step runs ${steps.join(" ")}`);
  return ok;
};
process.exit(cases.map(judge).every(Boolean) ? 0 : 1);
