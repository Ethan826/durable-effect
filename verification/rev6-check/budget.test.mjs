// budget.test.mjs: self-check of budget.mjs and tier.mjs's --budget
// (issue #57). In process, runShares runs with a fake clock, timer and
// workers, so the budget runs out at a chosen point; a run not ended 2 s
// after it should have fails. tier.mjs runs as a child process at 1 1 1,
// shard 0/2, and at 1 2 1 for a run long enough to stop. Takes minutes,
// mostly at 1 2 1. Prints "all passed", or FAIL lines and exits 1.
import { spawnSync } from "node:child_process";
import { mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { fileURLToPath } from "node:url";
import { runShares } from "./budget.mjs";

const show = (value) => JSON.stringify(value);
const numeric = (a, b) => a - b;
let failures = 0;
const check = (ok, what) => {
  if (ok) return;
  console.log(`FAIL ${what}`);
  failures += 1;
};

// Fakes for runShares, at clock time 1000 + used. A fake worker's
// terminate calls its exit at once, as a real termination's exit follows.
const fakes = (budget, used) => {
  const f = { kept: [], workers: [], sets: [], clears: [] };
  const set = (fire, ms) => f.sets[f.sets.push({ fire, ms }) - 1];
  const clear = (handle) => f.clears.push(handle);
  const spawn = (share, on) => {
    const w = { share, on, terminated: 0 };
    f.workers.push(w);
    const terminate = () => { w.terminated += 1; on.exit(1); };
    return { terminate };
  };
  const keep = (r) => f.kept.push(r.index);
  const now = () => 1000 + used;
  f.deps = { budget, start: 1000, now, timer: { set, clear }, spawn, keep };
  return f;
};

// The run's result, or "hung" when it has not ended within 2 s.
const within = (promise) => {
  let timer;
  const wait = (resolve) => { timer = setTimeout(resolve, 2000, "hung"); };
  const stop = () => clearTimeout(timer);
  return Promise.race([promise, new Promise(wait)]).finally(stop);
};

// What the fake workers do once the run has started: each step is
// [worker, event, value], or FIRE for the timer (if it was ever set).
const FIRE = "fire";
const rec = (worker, index) => [worker, "record", { index }];
const done = (worker) => [worker, "done"];
const play = async (budget, used, shares, ...steps) => {
  const f = fakes(budget, used);
  const run = runShares(f.deps, shares);
  for (const step of steps) {
    if (step === FIRE) f.sets[0]?.fire();
    else f.workers[step[0]].on[step[1]](step[2]);
  }
  return { f, r: await within(run) };
};
const terminatedOf = (w) => w.terminated;
const terminations = (f) => show(f.workers.map(terminatedOf));

// Records out of index order, two workers running when the timer fires,
// then a record through a running worker's callback, too late to keep.
const checkPartial = async () => {
  const { f, r } = await play(60, 400, [[0, 3], [1, 4], [2, 5]],
    rec(2, 2), rec(0, 0), rec(0, 3), done(0), FIRE, rec(1, 1));
  check(r.status === "stopped", `partial: the run ended ${show(r)}`);
  check(f.sets[0]?.ms === 59_600, "partial: the timer is not the time left");
  check(show(f.kept) === "[2,0,3]" && show(r.unfinished) === "[1,4,5]",
    `partial: kept ${show(f.kept)}, unfinished ${show(r.unfinished)}`);
  check(terminations(f) === "[0,1,1]", `partial: ${terminations(f)}`);
};

// An exit before done, even with status 0, or an error, with a budget
// and without: the run fails and the other worker is terminated.
const EARLY = [["exit", 0, /code 0 unfinished/],
  ["error", new Error("boom"), /boom/]];
const checkEarlyEnd = async () => {
  for (const [event, value, said] of EARLY) {
    for (const budget of [60, null]) {
      const { f, r } = await play(budget, 0, [[0], [1]], [0, event, value]);
      const what = `${event}, budget ${budget}`;
      check(r.status === "error" && said.test(r.error),
        `${what}: ${show(r)}`);
      check(terminations(f) === "[0,1]", `${what}: not terminated`);
      check(budget === null || f.clears[0] === f.sets[0],
        `${what}: the timer is left set`);
    }
  }
};

const checkNoBudget = async () => {
  const { f, r } = await play(null, 10 ** 9, [[0, 2], [1]],
    rec(0, 0), rec(1, 1), rec(0, 2), done(0), done(1));
  check(r.status === "complete" && show(f.kept) === "[0,1,2]",
    `no budget: ${show(r)}, kept ${show(f.kept)}`);
  check(terminations(f) === "[0,0]" && f.sets.length === 0,
    "no budget: a worker terminated or a timer set");
};

// A spent or zero budget, or a timer (set for the whole budget even on a
// clock set back) firing first. Row: budget, ms used, ends, timer ms.
const STOPPED = [[5, 5000, "[]"], [5, 7000, "[]"], [0, 0, "[]"],
  [0, -1, "[]"], [60, 0, "[1,1]", 60_000], [60, -500, "[1,1]", 60_000]];
const checkStopped = async () => {
  for (const [budget, used, ended, ms] of STOPPED) {
    const { f, r } = await play(budget, used, [[0, 2], [1, 3]], FIRE);
    check(r.status === "stopped" && show(r.unfinished) === "[0,1,2,3]" &&
      terminations(f) === ended && f.sets[0]?.ms === ms,
    `stopped ${show([budget, used, r, terminations(f), f.sets[0]?.ms])}`);
  }
};

const checkEndings = async () => {
  const quick = await play(86_400, 0, [[0]], rec(0, 0), done(0));
  check(quick.r.status === "complete" && quick.f.sets.length === 1 &&
    quick.f.clears[0] === quick.f.sets[0], "a finished run keeps its timer");
  const { f, r } = await play(60, 0, [[0], [1]],
    rec(0, 0), done(0), rec(1, 1), FIRE);
  check(r.status === "complete" && r.unfinished.length === 0 &&
    terminations(f) === "[0,1]",
  `the timer after the last record: ${show(r)}, ${terminations(f)}`);
};

const TIER = fileURLToPath(new URL("./tier.mjs", import.meta.url));
const tier = (args, timeout = 600_000) => {
  const r = spawnSync(process.execPath, [TIER, ...args],
    { encoding: "utf8", timeout });
  return { code: r.status, out: r.stdout, err: r.stderr };
};
const POS = ["1", "1", "1", "2", "2000000", "main", "--shard", "0/2"];
// The header's timing and worker text, the one part that may differ.
const norm = (out) => out.replace(/ leaves, \d+ s on \d+ workers/, "");
const indexOfLine = (line) => JSON.parse(line).index;
const indices = (text) => text.split("\n").filter(Boolean).map(indexOfLine);
const sorted = (list) => show([...list].sort(numeric));
const unfinishedLine = (index) => `unfinished ${index}\n`;

const checkStop = (path, lines, want) => {
  const prefix = lines.slice(0, 3).join("");
  writeFileSync(path, prefix + lines[3].slice(0, 20));
  const stop = tier([...POS, "--out", path, "--budget", "0"]);
  const listed = indices(lines.slice(3).join("")).sort(numeric)
    .map(unfinishedLine).join("");
  check(stop.code === 3 && stop.out === `${listed}TIER STOPPED\n` &&
    /no program finished within the budget/.test(stop.err),
  `budget 0 on a cut file: exit ${stop.code}, ${show(stop)}`);
  check(readFileSync(path, "utf8") === prefix, "the cut is not removed");
  const resumed = tier([...POS, "--out", path]);
  check(resumed.code === 0 && norm(resumed.out) === want,
    `the resumed report differs: ${resumed.out}${resumed.err}`);
  const after = readFileSync(path, "utf8");
  check(after.startsWith(prefix), "resuming changed the file's prefix");
  check(sorted(indices(after)) === sorted(indices(lines.join(""))),
    "resumed: not every index once, as in the uninterrupted file");
};

// A complete file under --budget 0 and 86400, a passing one and one at
// cap 1 that fails, then a fresh run under a budget it does not reach.
const checkComplete = (dir, want) => {
  for (const budget of ["0", "86400"]) {
    const r = tier([...POS, "--out", join(dir, "full"), "--budget", budget]);
    check(r.code === 0 && norm(r.out) === want, `complete, ${budget}`);
  }
  const capOne = ["1", "1", "1", "2", "1", "main", "--shard", "0/2",
    "--out", join(dir, "cap1")];
  const fails = tier(capOne);
  const again = tier([...capOne, "--budget", "0"]);
  check(fails.code === 1 && fails.out.endsWith("TIER FAILS\n") &&
    again.code === 1 && norm(again.out) === norm(fails.out),
  `cap 1 under budget 0: exit ${again.code}, ${again.out}`);
  const small = tier([...POS, "--out", join(dir, "small"), "--budget", "120"]);
  check(small.code === 0 && norm(small.out) === want, "a budget not reached");
};

// Lines removed from the middle, with a kept index between them.
const lineOrder = (a, b) => indexOfLine(a) - indexOfLine(b);
const checkGaps = (path, lines, want) => {
  const byIndex = [...lines].sort(lineOrder);
  const gone = [byIndex[1], byIndex[3], byIndex[4]];
  const isKept = (line) => !gone.includes(line);
  writeFileSync(path, byIndex.filter(isKept).join(""));
  const r = tier([...POS, "--out", path]);
  check(r.code === 0 && norm(r.out) === want, "gaps: the report differs");
  const after = readFileSync(path, "utf8");
  check(sorted(indices(after)) === sorted(indices(lines.join(""))),
    "gaps: the missing indices are not each added once");
};

const PROBE = ["1", "1", "1", "1", "2000000", "main", "--budget", "0"];
const BAD = [[""], ["-1"], ["1x"], ["1e3"], ["0x10"], ["86401"],
  ["5", "--budget", "5"], []];
const checkArgs = (path) => {
  check(tier(PROBE).code === 3, "plan's probe does not exit 3");
  for (const bad of BAD) {
    const r = tier([...POS, "--budget", ...bad]);
    check(r.code === 2 && r.err.startsWith("usage:"), `--budget ${bad}`);
  }
  writeFileSync(path, "{not json\n");
  const r = tier([...POS, "--out", path, "--budget", "0"]);
  check(r.code === 2 && r.err.includes(`${path} line 1:`),
    `a malformed line under budget 0 exits ${r.code}`);
};

// 1 2 1 on one worker runs minutes; a 1 s budget stops it in about 1.1 s.
const AT_121 = ["1", "2", "1"];
const checkLong = (path) => {
  const begun = Date.now();
  const stop = tier([...AT_121, "1", "2000000", "main", "--out", path,
    "--budget", "1"], 60_000);
  const secs = (Date.now() - begun) / 1000;
  check(stop.code === 3 && stop.out.endsWith("\nTIER STOPPED\n") &&
    secs >= 1 && secs < 4, `budget 1: exit ${stop.code} after ${secs} s`);
  const resumed = tier([...AT_121, "4", "2000000", "main", "--out", path]);
  const whole = tier(AT_121);
  check(whole.code === 0 && norm(resumed.out) === norm(whole.out),
    "budget 1 at 1 2 1: resuming gives another report");
};

const checkCommandLine = (dir) => {
  const full = tier([...POS, "--out", join(dir, "full")]);
  check(full.code === 0, `the uninterrupted run exits ${full.code}`);
  const lines = readFileSync(join(dir, "full"), "utf8").split(/(?<=\n)/);
  console.log(`${lines.length} programs at 1 1 1, shard 0/2`);
  checkStop(join(dir, "cut"), lines, norm(full.out));
  checkComplete(dir, norm(full.out));
  checkGaps(join(dir, "gaps"), lines, norm(full.out));
  checkArgs(join(dir, "bad"));
  checkLong(join(dir, "long"));
};

const main = async () => {
  for (const step of [checkPartial, checkEarlyEnd, checkNoBudget,
    checkStopped, checkEndings]) await step();
  console.log(`in process: ${failures} failed`);
  const dir = mkdtempSync(join(tmpdir(), "budget-test-"));
  try {
    checkCommandLine(dir);
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
  console.log(failures === 0 ? "all passed" : `${failures} failed`);
  process.exitCode = failures === 0 ? 0 : 1;
};

await main();
