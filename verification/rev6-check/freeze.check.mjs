// freeze.check.mjs: part 1's §7.3 in the freeze (§7.4, #59). Once a run's
// own result is consumed, its deadline leaves the race (C23), frozen or
// not: no `abort` with cause `deadline` may follow, read from the trace.
// Two witnesses pin both sides of the rule; then every continuation of the
// #59 prefix, all of 1-2-1 and seeded walks at 1-3-2 are checked.
// Prints `all passed`, or FAIL lines and exits 1.

import * as M from "./model.mjs";

const OPTIONS = { limits: { readings: [0] } };
const EXHAUST = { fibers: 1, statements: 2, ops: 1 };
const SAMPLE = { bounds: { fibers: 1, statements: 3, ops: 2 }, size: 3000 };
const WALKS = 200;

// Index 5040 of M.programs({ fibers: 1, statements: 3, ops: 2 }).
const PROGRAM = { fibers: [{ id: "f0", daemon: false, body: [
  { s: "run", op: "r1", behaviour: "ignoreOk", deadline: 1 },
  { s: "run", op: "r2", behaviour: "ignoreRetryable" },
  { s: "await", op: "r2" }] }] };
const PROGRAM_INDEX = 5040;

// #59: r2's retryable failure freezes attempt 1; the race then consumes
// entry 8 (r1's result) and, before the fix, entry 9 (r1's deadline).
const CONSUMED_FIRST = ["ended", "sample:0:0", "tick", "cancel", "tick",
  "cancel", "tick", "settle:2", "settle:4", "ack:2", "fire:3", "ended"];
// Kept by the rule (C25): r1's deadline fires before r1's result is acked,
// so attempt 1's freeze consumes entry 8 (the deadline), aborts r1, and
// then still consumes entry 9 (r1's result) for the next attempt (M11).
const DEADLINE_FIRST = ["ended", "sample:0:0", "tick", "cancel", "tick",
  "cancel", "settle:2", "settle:4", "fire:3", "ack:2", "ended"];
// 1-2-1 has one run, so it cannot meet #59; every continuation of the #59
// witness up to r1 settling is walked too, so an exhaustive part can.
const PREFIX = CONSUMED_FIRST.slice(0, CONSUMED_FIRST.indexOf("settle:2") + 1);

const fail = (message) => {
  process.exitCode = 1;
  console.log(`FAIL ${message}`);
};

const isRunIssue = (event) => event.t === "issue" &&
  event.cmd.c === "run" && event.cmd.op !== "sample";
const runEntry = (event) => [event.cmdIdx, event.cmd.op];
// The run each command index names, from the attempt's issue events.
const runsByIdx = (trace) => new Map(trace.filter(isRunIssue).map(runEntry));

// The run whose own result `event` consumes, if any.
const consumedRun = (runs, event) =>
  event.t === "consume" && event.entry.e === "notif"
    ? runs.get(event.entry.of) : undefined;
const isDeadlineAbort = (event) =>
  event.t === "abort" && event.cause === "deadline";

/** The first deadline abort of a run after the consume of the run's own
 * result, as positions in the trace, or null. */
const lateAbort = (trace) => {
  const runs = runsByIdx(trace);
  const consumedAt = new Map();
  for (const [pos, event] of trace.entries()) {
    const op = consumedRun(runs, event);
    if (op !== undefined && !consumedAt.has(op)) consumedAt.set(op, pos);
    if (isDeadlineAbort(event) && consumedAt.has(event.op)) {
      return { op: event.op, consumed: consumedAt.get(event.op), at: pos };
    }
  }
  return null;
};

// The state after replaying `path`, or null when the model no longer
// offers the path.
const replay = (path) => {
  let state = M.initial(PROGRAM, OPTIONS);
  for (const choice of path) {
    if (!M.choices(state).includes(choice)) return null;
    state = M.step(state, choice);
  }
  return state;
};

const replayAttempt = (path, n) => {
  const state = replay(path);
  const numbered = (attempt) => attempt.n === n;
  return state && (M.history(state).attempts.find(numbered) ?? null);
};

const consumes = (idx) => (event) =>
  event.t === "consume" && event.entryIdx === idx;
const isFreeze = (event) => event.t === "freeze";
const abortsR1 = (event) => event.t === "abort" && event.op === "r1";
const deadlineAbortsR1 = (event) => isDeadlineAbort(event) && abortsR1(event);

const checkProgramIndex = () => {
  const programs = [...M.programs(SAMPLE.bounds)];
  const found = JSON.stringify(programs[PROGRAM_INDEX]);
  if (found !== JSON.stringify(PROGRAM)) {
    fail(`program ${PROGRAM_INDEX} of 1-3-2 is not the witness's`);
  }
};

// Ruling 2: entry 8 consumed in the freeze, 9 not, and r1 not aborted.
const checkConsumedFirst = () => {
  const attempt = replayAttempt(CONSUMED_FIRST, 1);
  if (!attempt) return fail("result-first witness no longer replays");
  const trace = attempt.trace;
  const at8 = trace.findIndex(consumes(8));
  const frozenAt = trace.findIndex(isFreeze);
  if (at8 < 0 || frozenAt < 0 || at8 < frozenAt) {
    return fail("result-first witness: entry 8 not consumed in the freeze");
  }
  if (trace.some(consumes(9))) {
    fail("result-first witness: entry 9 (r1's deadline) is consumed");
  }
  if (trace.slice(at8 + 1).some(abortsR1)) {
    fail("result-first witness: r1 aborted after entry 8 was consumed");
  }
};

const firstAt = (trace) => (test) => trace.findIndex(test);
const follows = (pos, i, all) => pos > (i === 0 ? -1 : all[i - 1]);

// C25: in the freeze, r1's deadline (entry 8, of command 3) is consumed,
// then r1 is aborted, and only then is r1's own result consumed.
const checkDeadlineFirst = () => {
  const attempt = replayAttempt(DEADLINE_FIRST, 1);
  if (!attempt) return fail("deadline-first witness no longer replays");
  const trace = attempt.trace;
  const runs = runsByIdx(trace);
  const isR1Result = (event) => consumedRun(runs, event) === "r1";
  const order = [isFreeze, consumes(8), deadlineAbortsR1, isR1Result]
    .map(firstAt(trace));
  if (trace[order[1]]?.entry.of !== 3 || !order.every(follows)) {
    fail(`deadline-first witness: freeze, deadline consume, abort and ` +
      `result consume at ${order}, not in that order`);
  }
};

const ZERO = { histories: 0, attempts: 0, lateAborts: 0, inFreeze: 0 };
const counts = { ...ZERO };

// Results of runs consumed after a freeze: the case #59 is about.
const resultsInFreeze = (trace) => {
  const runs = runsByIdx(trace);
  const isResult = (event) => consumedRun(runs, event) !== undefined;
  const frozenAt = trace.findIndex(isFreeze);
  return frozenAt < 0 ? 0 : trace.slice(frozenAt).filter(isResult).length;
};

const checkHistory = (state) => {
  const history = M.history(state);
  counts.histories += 1;
  for (const attempt of history.attempts) {
    counts.attempts += 1;
    counts.inFreeze += resultsInFreeze(attempt.trace);
    const late = lateAbort(attempt.trace);
    if (!late) continue;
    counts.lateAborts += 1;
    if (counts.lateAborts > 3) continue;
    const where = `${JSON.stringify(history.program)} attempt ${attempt.n}`;
    fail(`${where}: ${late.op}'s result consumed at ${late.consumed}, ` +
      `deadline abort at ${late.at}`);
  }
};

// Checks every history that continues from `start`.
const exhaust = (start) => {
  const stack = [start];
  while (stack.length > 0) {
    const state = stack.pop();
    const choices = M.choices(state);
    if (choices.length === 0) checkHistory(state);
    for (const choice of choices) stack.push(M.step(state, choice));
  }
};

let seed = 20261210;
const random = (n) => {
  seed = (Math.imul(seed, 1103515245) + 12345) >>> 0;
  return (seed >>> 8) % n;
};

// Endings cut a walk short before a run's result meets the freeze, so a
// walk takes one only one time in ENDING_ODDS if it has another choice.
const ENDINGS = new Set(["crash", "kill", "ended", "suspend", "end"]);
const ENDING_ODDS = 10;
const isGoing = (choice) => !ENDINGS.has(choice);
const pick = (choices) => {
  const going = choices.filter(isGoing);
  const end = going.length === 0 || random(ENDING_ODDS) === 0;
  const pool = end ? choices : going;
  return pool[random(pool.length)];
};

const walk = (program) => {
  let state = M.initial(program, OPTIONS);
  for (let c = M.choices(state); c.length > 0; c = M.choices(state)) {
    state = M.step(state, pick(c));
  }
  checkHistory(state);
};

// A seeded reservoir sample, so the choice does not depend on how many
// programs the bounds give.
const sample = (bounds, size) => {
  const kept = [];
  let seenCount = 0;
  for (const program of M.programs(bounds)) {
    seenCount += 1;
    const slot = kept.length < size ? kept.length : random(seenCount);
    if (slot < size) kept[slot] = program;
  }
  return kept;
};

// Prints the counts and fails a part that checked nothing, or, when
// `meetsFreeze`, one that never consumed a run's result in a freeze.
let partStart = Date.now();
const report = (label, meetsFreeze = false) => {
  const seconds = ((Date.now() - partStart) / 1000).toFixed(1);
  partStart = Date.now();
  console.log(`${label}: ${counts.histories} histories, ` +
    `${counts.attempts} attempts, ${counts.inFreeze} run results ` +
    `consumed in a freeze, ${counts.lateAborts} late deadline aborts ` +
    `(${seconds}s)`);
  if (!counts.histories || !counts.attempts) fail(`${label} checked nothing`);
  if (meetsFreeze && counts.inFreeze === 0) fail(`${label} met no freeze`);
  Object.assign(counts, ZERO);
};

const exhaustPrefix = () => {
  const state = replay(PREFIX);
  if (state) exhaust(state);
  else fail("the #59 witness prefix no longer replays");
  report("5040 after the #59 prefix, exhaustive", true);
};

const main = () => {
  checkProgramIndex();
  checkConsumedFirst();
  checkDeadlineFirst();
  partStart = Date.now();
  exhaustPrefix();
  for (const p of M.programs(EXHAUST)) exhaust(M.initial(p, OPTIONS));
  report("1-2-1 exhaustive");
  for (const program of sample(SAMPLE.bounds, SAMPLE.size)) {
    for (let i = 0; i < WALKS; i += 1) walk(program);
  }
  report(`1-3-2 sample of ${SAMPLE.size}, ${WALKS} walks each`);
  if (!process.exitCode) console.log("all passed");
};

main();
