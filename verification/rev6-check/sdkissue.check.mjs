// sdkissue.check.mjs: checks that the model records, as `sdkIssue` trace
// events (HISTORY.md, Trace events), every command the SDK issues itself.
// Three witnesses from #55, and one replayed cancel, must show one
// `sdkIssue` each at known indices. Every history at 1-2-1, and random
// walks over a seeded sample at 2-3-3, must keep the event's contract
// (see checkAttempt). causes.corpus.mjs's forced mismatch at an SDK slot
// must pass too. Prints `all passed`, or FAIL and exits 1.
// Usage: node sdkissue.check.mjs

import * as M from "./model.mjs";
import { sdkSlotProblem } from "./causes.corpus.mjs";

const OPTIONS = { limits: { readings: [0] } };
const EXHAUST = { fibers: 1, statements: 2, ops: 1 };
const SAMPLE = { bounds: { fibers: 2, statements: 3, ops: 3 }, size: 200 };
const WALKS = 20;
const fiber = (body) => ({ fibers: [{ id: "f0", daemon: false, body }] });
const PATH_AB = ["sample:0:0", "tick", "tick", "tick", "settle:2", "ack:2",
  "cancel", "suspend", "cancel", "ended"];
const PATH_C = ["sample:0:0", "tick", "tick", "tick", "settle:3", "ack:3",
  "cancel", "suspend", "cancel", "ended"];

// The owner's measurements (#55), in attempt 1: when the SDK observes the
// cancel entry signalIdx, it issues a cancelCall whose journal index is
// cmdIdx; the call it cancels is that command's cmd.target. D is a
// review case: attempt 1 replays the cancelCall rather than appending it.
const WITNESSES = [
  { name: "A", path: PATH_AB, cmdIdx: 8, signalIdx: 5, program: fiber([
    { s: "run", op: "r1", behaviour: "ignoreOk" },
    { s: "call", op: "c1", result: "terminal" },
    { s: "race", ops: ["c1", "r1"] }]) },
  { name: "B", path: PATH_AB, cmdIdx: 8, signalIdx: 5, program: fiber([
    { s: "run", op: "r1", behaviour: "mapAbort" },
    { s: "call", op: "c1", result: "terminal" },
    { s: "await", op: "r1" }]) },
  { name: "C", path: PATH_C, cmdIdx: 9, signalIdx: 6, program: fiber([
    { s: "call", op: "c1", result: "ok" },
    { s: "run", op: "r1", behaviour: "mapAbort", deadline: 1 },
    { s: "await", op: "r1" }]) },
  { name: "D", cmdIdx: 4, signalIdx: 3,
    path: ["sample:0:0", "cancel", "suspend", "cancel", "suspend"],
    program: fiber([{ s: "call", op: "c1", result: "ok" }]) },
];
const fail = (message) => (console.log(`FAIL ${message}`), process.exit(1));
const replay = (program, path) => {
  let state = M.initial(program, OPTIONS);
  for (const choice of path) state = M.step(state, choice);
  return M.history(state);
};
const isSdkIssue = (event) => event.t === "sdkIssue";
const signalOf = ({ cmdIdx, signalIdx }) => ({ cmdIdx, signalIdx });
const witnessAttempt = (witness) =>
  replay(witness.program, witness.path).attempts[1];
const checkWitness = (witness) => {
  const attempt = witnessAttempt(witness);
  const found = attempt ? attempt.trace.filter(isSdkIssue) : [];
  const want = JSON.stringify([signalOf(witness)]);
  const got = JSON.stringify(found.map(signalOf));
  if (got !== want) {
    fail(`witness ${witness.name}: attempt 1 has sdkIssue ${got}, ` +
      `expected ${want}`);
  }
};
const isSdkCancel = (entry) =>
  entry && entry.e === "cmd" && entry.cmd.c === "cancelCall" &&
  entry.cmd.by === "sdk";
const isCmd = (entry) => entry.e === "cmd";
const indexOf = (entry) => entry.idx;
const cmdIndices = (journal) => journal.filter(isCmd).map(indexOf);
// A mismatch attempt's last issue was never persisted, so it occupies no
// SDK command slot (de-19, F4); it is left out.
const persisted = ({ trace, end }) => end.detail === "mismatch" &&
  trace.at(-1)?.t === "issue" ? trace.slice(0, -1) : trace;

// An event that announces a command the attempt issued: the executor's
// `issue` when it got an index, or an `sdkIssue`.
const announcesIssue = (event) =>
  (event.t === "issue" && event.cmdIdx >= 0) || isSdkIssue(event);
const eventCmdIdx = (event) => event.cmdIdx;
// Commands the attempt appended are announced in journal order.
const liveProblem = (attempt, order) => {
  const isNew = (idx) => idx >= attempt.journalIn.length;
  const added = cmdIndices(attempt.journalOut).filter(isNew);
  const got = order.filter(isNew);
  if (JSON.stringify(got) === JSON.stringify(added)) return null;
  return `appended ${JSON.stringify(added)}, announced ` +
    `${JSON.stringify(got)}`;
};
// The cancel entries the trace consumed.
const isConsume = (event) => event.t === "consume";
const consumedEntry = (event) => event.entryIdx;
const consumedIndices = (trace) =>
  new Set(trace.filter(isConsume).map(consumedEntry));
// A3: the SDK issues its cancels when its await observes a signal, before
// that signal's `consume`. So if the trace consumes every cancel entry
// before a replayed sdk cancelCall, the attempt reached and issued it.
// This is decided from the journal and the consumes, not from sdkIssue.
const replayedProblem = (attempt, sdkSet) => {
  const consumed = consumedIndices(attempt.trace);
  const replayed = attempt.journalOut.slice(0, attempt.journalIn.length);
  let allSeen = true;
  for (const entry of replayed) {
    if (isSdkCancel(entry) && allSeen && !sdkSet.has(entry.idx)) {
      return `replayed sdk cancelCall ${entry.idx} has no sdkIssue`;
    }
    if (entry.e === "cancel" && !consumed.has(entry.idx)) allSeen = false;
  }
  return null;
};

const eventProblem = (attempt, event, seen) => {
  const entry = attempt.journalOut[event.cmdIdx];
  const signal = attempt.journalOut[event.signalIdx];
  if (seen.has(event.cmdIdx)) return `two sdkIssue at ${event.cmdIdx}`;
  seen.add(event.cmdIdx);
  if (!isSdkCancel(entry)) return `sdkIssue at ${event.cmdIdx} not sdk`;
  if (JSON.stringify(entry.cmd) !== JSON.stringify(event.cmd)) {
    return `sdkIssue at ${event.cmdIdx} names another command`;
  }
  if (!signal || signal.e !== "cancel" || event.signalIdx >= event.cmdIdx) {
    return `sdkIssue at ${event.cmdIdx} has signal ${event.signalIdx}`;
  }
  return null;
};

// An announcement's type must match its journal entry's issuer: an sdk
// cancelCall only by `sdkIssue`, any other command only by `issue`; and
// no command is announced by both.
const issuerProblem = (attempt, event, kinds) => {
  const idx = event.cmdIdx;
  const prior = kinds.get(idx);
  kinds.set(idx, event.t);
  if (prior && prior !== event.t) return `command ${idx} announced by both`;
  if (isSdkCancel(attempt.journalOut[idx]) === isSdkIssue(event)) return null;
  return `command ${idx} announced by ${event.t}, not by its issuer`;
};

const kindProblem = (attempt, sdkSet) => {
  const announced = persisted(attempt).filter(announcesIssue);
  const kinds = new Map();
  for (const event of announced) {
    const problem = issuerProblem(attempt, event, kinds);
    if (problem) return problem;
  }
  const order = announced.map(eventCmdIdx);
  return liveProblem(attempt, order) || replayedProblem(attempt, sdkSet);
};

/** The problem with one attempt's sdkIssue events, or null. */
const checkAttempt = (attempt) => {
  const seen = new Set();
  for (const event of attempt.trace.filter(isSdkIssue)) {
    const problem = eventProblem(attempt, event, seen);
    if (problem) return problem;
  }
  return kindProblem(attempt, seen);
};

const isNotSdkIssue = (event) => !isSdkIssue(event);
const withoutSdkIssue = (trace) => trace.filter(isNotSdkIssue);
// Adds an executor `issue` beside each sdkIssue, for the same command.
const executorToo = (event) => isSdkIssue(event)
  ? [event, { t: "issue", fiber: "f0", cmdIdx: event.cmdIdx, cmd: event.cmd }]
  : [event];
const withExecutorIssue = (trace) => trace.flatMap(executorToo);

// Shows the check can fail: witness D's trace, changed, must be refused.
const selfTest = (label, change) => {
  const attempt = witnessAttempt(WITNESSES[3]);
  const problem = checkAttempt({ ...attempt, trace: change(attempt.trace) });
  if (!problem) fail(`self-test: D ${label} was accepted`);
  console.log(`self-test: D ${label} refused (${problem})`);
};

const counts = { histories: 0, attempts: 0, sdkIssues: 0 };
const checkHistory = (state) => {
  const history = M.history(state);
  counts.histories += 1;
  for (const attempt of history.attempts) {
    counts.attempts += 1;
    counts.sdkIssues += attempt.trace.filter(isSdkIssue).length;
    const problem = checkAttempt(attempt);
    const where = `${JSON.stringify(history.program)} attempt ${attempt.n}`;
    if (problem) fail(`${where}: ${problem}`);
  }
};

const exhaust = (program) => {
  const stack = [M.initial(program, OPTIONS)];
  while (stack.length > 0) {
    const state = stack.pop();
    const choices = M.choices(state);
    if (choices.length === 0) checkHistory(state);
    for (const choice of choices) stack.push(M.step(state, choice));
  }
};

let seed = 20261129;
const random = (n) => {
  seed = (Math.imul(seed, 1103515245) + 12345) >>> 0;
  return (seed >>> 8) % n;
};

const walk = (program) => {
  let state = M.initial(program, OPTIONS);
  let choices = M.choices(state);
  while (choices.length > 0) {
    state = M.step(state, choices[random(choices.length)]);
    choices = M.choices(state);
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

const report = (label) => {
  console.log(`${label}: ${counts.histories} histories, ` +
    `${counts.attempts} attempts, ${counts.sdkIssues} sdkIssue events`);
  Object.assign(counts, { histories: 0, attempts: 0, sdkIssues: 0 });
};

const main = () => {
  for (const witness of WITNESSES) checkWitness(witness);
  console.log("witnesses A, B, C, D: one sdkIssue each, as measured");
  selfTest("without its sdkIssue", withoutSdkIssue);
  selfTest("with an executor issue too", withExecutorIssue);
  for (const program of M.programs(EXHAUST)) exhaust(program);
  report("1-2-1 exhaustive");
  for (const program of sample(SAMPLE.bounds, SAMPLE.size)) {
    for (let i = 0; i < WALKS; i += 1) walk(program);
  }
  report(`2-3-3 sample of ${SAMPLE.size}, ${WALKS} walks each`);
  const forced = sdkSlotProblem(M, checkAttempt);
  if (forced) fail(`forced mismatch at an SDK slot: ${forced}`);
  console.log("forced mismatch at an SDK slot (outside the domain): passes");
  console.log("all passed");
};

main();
