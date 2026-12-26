// causes.corpus.mjs: the corpus of causes.check.mjs and
// tools/causes-baseline.mjs (de-19). Programs and paths are pinned here as
// JSON, from the task's Appendix B and fixtures/issue55/. Limits: readings
// [0] for the issue55 five (their README); readings [0], and no ticks
// where ticks.mjs drops them, for the rest (the main tier's limits).
// It imports only ticks.mjs; the model is passed in by the caller. It
// also holds the forced mismatch controls of both checks.

import { dropsTicks } from "./ticks.mjs";

/** The seed of the random walks. */
export const SEED = 20261212;

/** Random walks per walked program. */
export const WALKS = 500;

const f0 = (body) => ({ id: "f0", daemon: false, body });
const f1 = (body, daemon = false) => ({ id: "f1", daemon, body });
const one = (body) => ({ fibers: [f0(body)] });

const CALL_UNINT = (result) => [{ s: "call", op: "c1", result },
  { s: "uninterruptible", body: [{ s: "await", op: "c1" }] }];

const ISSUE55 = {
  A: one([{ s: "run", op: "r1", behaviour: "ignoreOk" },
    { s: "call", op: "c1", result: "terminal" },
    { s: "race", ops: ["c1", "r1"] }]),
  B: one([{ s: "run", op: "r1", behaviour: "mapAbort" },
    { s: "call", op: "c1", result: "terminal" },
    { s: "await", op: "r1" }]),
  C: one([{ s: "call", op: "c1", result: "ok" },
    { s: "run", op: "r1", behaviour: "mapAbort", deadline: 1 },
    { s: "await", op: "r1" }]),
};

const K_ENSURE = (finalizer) => one([{ s: "sleep", op: "s1", ms: 1 },
  { s: "ensuring", body: [{ s: "await", op: "s1" }], finalizer }]);

// The witnesses' programs: issues #55, #61, #62 and #63.
const WITNESS_PROGRAMS = {
  "issue55-A": ISSUE55.A,
  "issue55-B": ISSUE55.B,
  "issue55-C": ISSUE55.C,
  "61-ok": one(CALL_UNINT("ok")),
  "61-terminal": one(CALL_UNINT("terminal")),
  "61-K1": K_ENSURE([{ s: "call", op: "c1", result: "ok" },
    { s: "await", op: "c1" }]),
  "62-K4": K_ENSURE([{ s: "call", op: "c1", result: "ok" },
    { s: "sleep", op: "s2", ms: 1 }, { s: "race", ops: ["c1", "s2"] }]),
  "63-K9": { fibers: [
    f0([{ s: "fork", fiber: "f1" }, { s: "sleep", op: "s1", ms: 1 },
      { s: "ensuring", body: [{ s: "await", op: "s1" }],
        finalizer: [{ s: "call", op: "c1", result: "ok" },
          { s: "await", op: "c1" }] }]),
    f1([{ s: "call", op: "c2", result: "ok" }, { s: "await", op: "c2" }])] },
  "63-minimal": { fibers: [
    f0([{ s: "fork", fiber: "f1" }, ...CALL_UNINT("ok")]),
    f1([{ s: "sleep", op: "s1", ms: 1 }, { s: "await", op: "s1" }])] },
};

// Appendix B's walked programs, and the Q8 control (F5).
const OTHER_PROGRAMS = {
  "fork-return": { fibers: [f0([{ s: "fork", fiber: "f1" },
    { s: "return" }]), f1(CALL_UNINT("ok"))] },
  "fork-return-daemon": { fibers: [f0([{ s: "fork", fiber: "f1" },
    { s: "return" }]), f1(CALL_UNINT("ok"), true)] },
  "sleep3": one([{ s: "sleep", op: "s1", ms: 3 }, { s: "await", op: "s1" }]),
  "race-sleeps": one([{ s: "call", op: "c1", result: "ok" },
    { s: "sleep", op: "s1", ms: 0 }, { s: "sleep", op: "s2", ms: 1 },
    { s: "race", ops: ["s1", "s2"] }, { s: "await", op: "c1" },
    { s: "return" }]),
  "Q8-daemon-closing": { fibers: [f0([{ s: "fork", fiber: "f1" },
    { s: "sleep", op: "s1", ms: 0 }, { s: "await", op: "s1" }]),
  f1(CALL_UNINT("ok"), true)] },
};

/** Every program of the corpus, by name, as JSON. */
export const PROGRAMS = { ...WITNESS_PROGRAMS, ...OTHER_PROGRAMS };

const AB_PATH = ["sample:0:0", "tick", "tick", "tick", "settle:2", "ack:2",
  "cancel", "suspend", "cancel", "ended"];
const K4_ONE = ["ended", "cancel", "sample:0:0", "sample:4:0"];

// The paths of fixtures/issue55 and issue #61's witnesses.
const PATHS_55_61 = [
  ["issue55/A-S13", "issue55-A", AB_PATH],
  ["issue55/B-S13", "issue55-B", AB_PATH],
  ["issue55/C-S13", "issue55-C", ["sample:0:0", "tick", "tick", "tick",
    "settle:3", "ack:3", "cancel", "suspend", "cancel", "ended"]],
  ["issue55/B-S15", "issue55-B", ["ended", "sample:0:0", "tick",
    "settle:2", "ack:2", "cancel", "cancel", "id:3", "sample:5:0"]],
  ["issue55/C-S15", "issue55-C", ["ended", "sample:0:0", "tick",
    "settle:3", "tick", "tick", "ack:3", "cancel", "cancel", "fire:4",
    "id:2", "sample:6:0"]],
  ["61-ok", "61-ok", ["ended", "cancel", "cancel", "sample:0:0",
    "sample:5:0", "sample:7:0", "id:4", "suspend"]],
  ["61-terminal", "61-terminal", ["ended", "cancel", "cancel",
    "sample:0:0", "sample:5:0", "sample:7:0", "id:4", "suspend"]],
  ["61-K1", "61-K1", ["ended", "cancel", "cancel", "sample:0:0",
    "sample:5:0", "sample:8:0", "id:7", "suspend"]],
  ["61-K1-one", "61-K1", ["ended", "cancel", "sample:0:0", "sample:4:0",
    "id:6", "suspend"]],
];

// The paths of issues #62 and #63's witnesses, and the Q8 control.
const PATHS_62_63 = [
  ["62-K4", "62-K4", ["ended", "cancel", "cancel", "sample:0:0",
    "sample:5:0", "sample:9:0", "fire:8", "id:7", "done:14",
    "sample:12:0"]],
  ["62-K4-a", "62-K4", [...K4_ONE, "fire:7", "id:6", "done:11",
    "sample:9:0"]],
  ["62-K4-b", "62-K4", [...K4_ONE, "id:6", "fire:7", "done:9",
    "sample:11:0"]],
  ["62-K4-c", "62-K4", [...K4_ONE, "id:6", "done:9", "fire:7",
    "sample:11:0"]],
  ["62-K4-d", "62-K4", [...K4_ONE, "fire:7", "sample:9:0"]],
  ["63-K9", "63-K9", ["ended", "sample:0:0", "id:3", "fire:2",
    "sample:6:0", "id:8", "cancel", "sample:13:0", "done:3", "done:8",
    "sample:16:0", "sample:19:0"]],
  ["63-minimal", "63-minimal", ["sample:0:0", "id:2", "cancel",
    "sample:7:0", "done:2", "sample:10:0"]],
  ["Q8-daemon-closing", "Q8-daemon-closing", ["sample:0:0", "id:3",
    "fire:2", "sample:6:0"]],
];

/** The fixed paths: [name, program name, path]. */
export const PATHS = [...PATHS_55_61, ...PATHS_62_63];

/** The programs walked at random, WALKS times each. Q8's program is a
 * fixed control only (F5). */
export const WALKED = Object.keys(PROGRAMS)
  .filter((name) => name !== "Q8-daemon-closing");

/** A program's limits: issue55's own, else the main tier's. */
export const limitsOf = (name) => {
  if (name.startsWith("issue55-")) return { readings: [0] };
  const noTicks = dropsTicks(PROGRAMS[name]);
  return noTicks ? { readings: [0], ticks: 0 } : { readings: [0] };
};

/** A seeded generator of integers below n (an LCG). */
export const makeRandom = (seed) => {
  let s = seed >>> 0;
  return (n) => {
    s = (Math.imul(s, 1103515245) + 12345) >>> 0;
    return (s >>> 8) % n;
  };
};

/** One random walk to a terminal state; returns its path. */
export const walkPath = (M, name, random) => {
  let state = M.initial(PROGRAMS[name], { limits: limitsOf(name) });
  const path = [];
  for (let c = M.choices(state); c.length > 0; c = M.choices(state)) {
    const choice = c[random(c.length)];
    path.push(choice);
    state = M.step(state, choice);
  }
  return path;
};

/** Replay a path on a program of the corpus; returns the history. */
export const replay = (M, name, path) => {
  let state = M.initial(PROGRAMS[name], { limits: limitsOf(name) });
  for (const choice of path) state = M.step(state, choice);
  return M.history(state);
};

// ---- the forced mismatch (F2): outside the model's domain ----

// The program text changes between attempts, which no handler does: a
// replay then meets a different command. It is here only to exercise
// the mismatch path (task de-19, F2). Attempt 0 issues sleep s1 at
// cmdIdx 2; attempt 1's text issues a run with a deadline there.
const MISMATCH_BEFORE = one([{ s: "sleep", op: "s1", ms: 1 },
  { s: "await", op: "s1" }]);
const MISMATCH_AFTER = one([{ s: "run", op: "r1", behaviour: "ok",
  deadline: 1 }, { s: "await", op: "r1" }]);

/** The forced mismatch's name and path: the text changes before
 * "crash". `last` is the command it must trace last: the changed text's
 * run r1, issued by f0, at the cmdIdx where the journal holds sleep s1. */
export const MISMATCH = { name: "forced-mismatch",
  path: ["sample:0:0", "crash"],
  last: { fiber: "f0", cmdIdx: 2, cmd: { c: "run", op: "r1" } } };

/** Replay the forced mismatch on model M; returns the history. */
export const replayMismatch = (M) => {
  let state = M.initial(MISMATCH_BEFORE, { limits: { readings: [0] } });
  state = M.step(state, MISMATCH.path[0]);
  state.program = MISMATCH_AFTER; // the change between attempts
  state = M.step(state, MISMATCH.path[1]);
  return M.history(state);
};

// ---- the forced mismatch at an SDK slot (review mxku80g5, N3) ----

// Also outside the model's domain, for sdkissue.check.mjs. Attempt 0
// records call c1, then the SDK's cancelCall at cmdIdx 4. The text then
// changes, and attempt 1 issues run r1 at that slot. Unless the check
// leaves the unpersisted run out, it finds an sdk slot announced by
// `issue`.
const CALL_C1 = { s: "call", op: "c1", result: "ok" };
const SDK_SLOT = { before: one([CALL_C1]),
  after: one([CALL_C1, { s: "run", op: "r1", behaviour: "ok" }]),
  last: { t: "issue", fiber: "f0", cmdIdx: 4, cmd: { c: "run", op: "r1" } } };

const slotIssue = ({ t, fiber, cmdIdx, cmd }) => ({ t, fiber, cmdIdx, cmd });

// The control is the case meant: the attempt ends in a mismatch on run
// r1, traced last, at a slot whose journal entry is the SDK's cancel.
const slotProblem = (attempt) => {
  const last = attempt?.trace.at(-1);
  const entry = attempt?.journalIn[4];
  const meant = attempt?.end.detail === "mismatch" && last &&
    JSON.stringify(slotIssue(last)) === JSON.stringify(SDK_SLOT.last) &&
    entry?.e === "cmd" && entry.cmd.by === "sdk";
  return meant ? null : `not a mismatch at the SDK slot: ${
    JSON.stringify(attempt?.trace.at(-1))}`;
};

/** Replay the forced mismatch at an SDK slot on model M, and return its
 * first problem: the case is not the one meant, or `check` finds one in
 * an attempt. */
export const sdkSlotProblem = (M, check) => {
  let state = M.initial(SDK_SLOT.before, { limits: { readings: [0] } });
  for (const choice of ["sample:0:0", "cancel", "suspend"]) {
    state = M.step(state, choice);
  }
  state.program = SDK_SLOT.after; // the change between attempts
  const { attempts } = M.history(M.step(state, "cancel"));
  const problems = attempts.map(check).filter(Boolean);
  return slotProblem(attempts[1]) || problems[0] || null;
};
