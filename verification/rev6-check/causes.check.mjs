// causes.check.mjs: the regression check of task de-19. For every entry of
// fixtures/causes-baseline.json, recorded from the model before de-19 by
// tools/causes-baseline.mjs, it replays the program and path (pinned in
// causes.corpus.mjs) on today's model and checks, with causes.lib.mjs:
// 1. every `issue` has a `cause`, every `deliver`, `interrupt` and
//    `release` a `turn`, and each turn named exists in that attempt;
// 2. with those fields removed, the history equals the baseline but for
//    the two allowed differences (an `exit` interrupt in place of
//    `closing` or `cancel`, and a mismatch attempt's mismatching issue);
// 3. the corpus holds at least one `exit` interrupt, and the Q8 control
//    (a daemon masked at closing) keeps its interrupt's cause `closing`;
// 4. the forced mismatch, outside the model's domain, traces the
//    mismatching issue (the changed text's run r1 at cmdIdx 2) last;
// 5. every mutant witness has well-formed fields, and two mutant paths
//    (sampleToCancel, cancelCompensation) carry the exact fields owed.
// Self-tests then change copies of passing histories and show that each
// part refuses them. Prints `all passed`, or FAIL and exits 1.
//   node verification/rev6-check/causes.check.mjs

import { readFileSync } from "node:fs";
import * as M from "./model.mjs";
import * as C from "./causes.corpus.mjs";
import { diffProblem, fieldProblem, isExecutorCancel, mutantPathProblem }
  from "./causes.lib.mjs";
import { mutantWitnesses, replayWitness } from "./witnesses.mjs";

const BASELINE = new URL("./fixtures/causes-baseline.json", import.meta.url);
const show = (value) => JSON.stringify(value);
const fail = (message) => (console.log(`FAIL ${message}`), process.exit(1));

const historyOf = (entry) => entry.forced ? C.replayMismatch(M)
  : C.replay(M, entry.program, entry.path);
const where = (entry) =>
  `${entry.name} (program ${entry.program}, path ${show(entry.path)})`;

const isExit = (e) => e.t === "interrupt" && e.cause === "exit";
const daemonClosing = (program) => (e) => e.t === "interrupt" &&
  e.cause === "closing" &&
  program.fibers.some((f) => f.id === e.fiber && f.daemon);
const events = (history) => history.attempts.flatMap((a) => a.trace);
const count = (history, test) => events(history).filter(test).length;

const problemOf = (history, base) =>
  fieldProblem(history) || diffProblem(history, base);

const tallyEntry = (entry, history, tally) => {
  const exits = count(history, isExit);
  if (exits > 0 && !tally.firstExit) tally.firstExit = where(entry);
  tally.exits += exits;
  const name = entry.program ?? entry.name;
  tally.byProgram[name] = (tally.byProgram[name] ?? 0) + exits;
  if (entry.name !== "Q8-daemon-closing") return;
  tally.daemonClosing += count(history, daemonClosing(history.program));
};

const checkEntry = (entry, tally) => {
  const history = historyOf(entry);
  const problem = problemOf(history, entry.history);
  if (problem) fail(`${where(entry)}: ${problem}`);
  tallyEntry(entry, history, tally);
  return history;
};

/** A problem with the positive counts (F5), or null. */
const countProblem = (tally) => {
  if (tally.exits === 0) return "no exit interrupt in the corpus";
  if (tally.daemonClosing === 0) {
    return "Q8 control: no daemon interrupt with cause closing";
  }
  return null;
};

// The forced mismatch: its last event is the changed text's run r1,
// issued at a replayed index whose journal entry is another command.
const mismatchProblem = (history) => {
  const attempt = history.attempts[history.attempts.length - 1];
  const last = attempt.trace[attempt.trace.length - 1];
  const entry = attempt.journalIn[last.cmdIdx];
  const want = C.MISMATCH.last;
  const traced = last.t === "issue" && last.fiber === want.fiber &&
    last.cmdIdx === want.cmdIdx &&
    show(last.cmd) === show(want.cmd) && entry?.e === "cmd" &&
    show(entry.cmd) !== show(last.cmd) &&
    attempt.end.detail === "mismatch" &&
    attempt.end.at === attempt.trace.length - 1;
  return traced ? null : `forced mismatch: last event ${show(last)}`;
};

// F3: a control mutant is meant to be caught, but its events must still
// carry well-formed fields. Each mutant's witness history is checked.
const checkMutants = () => {
  for (const name of Object.keys(mutantWitnesses)) {
    const problem = fieldProblem(replayWitness(name, { mutant: name }));
    if (problem) fail(`mutant ${name}'s witness: ${problem}`);
  }
  console.log(`mutant witnesses: fields well formed in all ` +
    `${Object.keys(mutantWitnesses).length}`);
};

// Review mxkt0yck, F1 and F2: mutant paths whose fields were once wrong.
// sampleToCancel's work named the cancel's entry, a turn the trace lacks;
// cancelCompensation's extra cancel must name the send's first id entry
// (ruling R3), entry 8 on its witness.
const COMPENSATION = mutantWitnesses.cancelCompensation;
const MUTANT_PATHS = [
  { mutant: "sampleToCancel", program: { fibers: [{ id: "f0",
    daemon: false, body: [{ s: "sleep", op: "s1", ms: 1 },
      { s: "await", op: "s1" }] }] },
  path: ["sample:0:0", "fire:2", "cancel", "sample:4:0"] },
  { mutant: "cancelCompensation", program: COMPENSATION.program,
    path: COMPENSATION.choices, cancel: { by: "id", entryIdx: 8 } },
];

const replayMutant = ({ mutant, program, path }) => {
  let state = M.initial(program, { mutant });
  for (const choice of path) state = M.step(state, choice);
  return M.history(state);
};

const TURNED = new Set(["deliver", "interrupt", "release"]);
const turnsShown = (history) => events(history)
  .filter((e) => TURNED.has(e.t) || isExecutorCancel(e))
  .map((e) => `${e.t}:${show(e.turn ?? e.cause)}`).join(" ");

const checkMutantPaths = () => {
  for (const spec of MUTANT_PATHS) {
    const history = replayMutant(spec);
    const problem = mutantPathProblem(spec, history);
    if (problem) fail(`mutant ${spec.mutant}, path ${show(spec.path)}: ` +
      problem);
    console.log(`mutant ${spec.mutant}: ${turnsShown(history)}`);
  }
};

// ---- self-tests: each change of a passing history is refused ----

const copy = (value) => structuredClone(value);
const findEvent = (kept, test) => {
  for (const { entry, history } of kept) {
    for (const attempt of history.attempts) {
      const i = attempt.trace.findIndex(test);
      if (i >= 0) return { entry, history, n: attempt.n, i };
    }
  }
  return fail("self-test: no history has the event to change");
};

const changed = (found, change) => {
  const history = copy(found.history);
  change(history.attempts[found.n].trace, found.i);
  return history;
};

const swapNext = (trace, i) => {
  [trace[i], trace[i + 1]] = [trace[i + 1], trace[i]];
};
const SELF_TESTS = [
  ["a release moved one place later",
    (e, i, trace) => e.t === "release" && i + 1 < trace.length, swapNext],
  ["a sleep's ms changed", (e) => e.t === "issue" && e.cmd.c === "sleep",
    (trace, i) => { trace[i].cmd.ms += 1; }],
  ["an issue without its cause", (e) => e.t === "issue",
    (trace, i) => { delete trace[i].cause; }],
  ["a deliver naming no turn", (e) => e.t === "deliver",
    (trace, i) => { trace[i].turn = 999; }],
  ["a daemon's closing interrupt labelled exit",
    (e) => e.t === "interrupt" && e.cause === "closing" && e.fiber === "f1",
    (trace, i) => { trace[i].cause = "exit"; }],
  ["an extra issue ending a non-mismatch attempt",
    (e) => e.t === "issue", (trace, i) => { trace.push(copy(trace[i])); }],
];

const selfTest = (kept, [label, test, change]) => {
  const found = findEvent(kept, test);
  const problem = problemOf(changed(found, change), found.entry.history);
  if (!problem) fail(`self-test: ${label} was accepted`);
  console.log(`self-test: ${label} refused (${problem.slice(0, 120)})`);
};

const selfTestCounts = () => {
  const problem = countProblem({ exits: 0, daemonClosing: 1 });
  if (!problem) fail("self-test: zero exit interrupts were accepted");
  console.log(`self-test: zero counts refused (${problem})`);
};

// The forced mismatch with its traced command replaced (review F3).
const selfTestMismatch = (forced) => {
  const history = copy(forced);
  history.attempts.at(-1).trace.at(-1).cmd = { c: "run", op: "wrong" };
  const problem = mismatchProblem(history);
  if (!problem) fail("self-test: a wrong mismatching command was accepted");
  console.log(`self-test: a wrong mismatching command refused`);
};

// A mutant path's executor cancel with the release's cause (review F2).
const selfTestMutantCause = () => {
  const spec = MUTANT_PATHS[1];
  const history = replayMutant(spec);
  const cancel = events(history).find(isExecutorCancel);
  cancel.cause = { by: "release", turn: cancel.cause.entryIdx };
  if (!mutantPathProblem(spec, history)) {
    fail("self-test: cancelCompensation's release cause was accepted");
  }
  console.log("self-test: cancelCompensation's release cause refused");
};

// The forced mismatch, outside the model's domain; returns its history.
const checkForced = (kept) => {
  const forced = kept.find(({ entry }) => entry.forced).history;
  const mismatch = mismatchProblem(forced);
  if (mismatch) fail(mismatch);
  const trace = forced.attempts.at(-1).trace;
  console.log(`forced mismatch (outside the model's domain): last event ` +
    `${show(trace.at(-1))}`);
  return forced;
};

const main = () => {
  const baseline = JSON.parse(readFileSync(BASELINE, "utf8"));
  console.log(`baseline: commit ${baseline.meta.commit}, seed ` +
    `${baseline.meta.seed}, ${baseline.entries.length} entries`);
  const tally = { exits: 0, daemonClosing: 0, firstExit: null,
    byProgram: {} };
  const kept = baseline.entries.map((entry) =>
    ({ entry, history: checkEntry(entry, tally) }));
  const problem = countProblem(tally);
  if (problem) fail(problem);
  console.log(`exit interrupts: ${tally.exits}, first in ` +
    `${tally.firstExit}; Q8 daemon closing interrupts: ` +
    `${tally.daemonClosing}`);
  console.log(`exit interrupts by program: ${show(tally.byProgram)}`);
  const forced = checkForced(kept);
  checkMutants();
  checkMutantPaths();
  for (const test of SELF_TESTS) selfTest(kept, test);
  selfTestCounts();
  selfTestMismatch(forced);
  selfTestMutantCause();
  console.log("all passed");
};

main();
