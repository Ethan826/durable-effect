// rules/base.mjs: the executor's constants, the mutant test,
// createExecutor, issuing commands (§6's count), the race's members and
// aborts. It imports nothing.

export const MAX_SAFE = 2 ** 53 - 1;
const LINK_MAX = 2; // step 7's maximum link length, standing in for 2^31-1
export { LINK_MAX };

export const mutant = (exec, name) => exec.cfg.mutant === name;

/** A fresh executor for one attempt. */
export const createExecutor = (program, config) => ({
  cfg: config, program,
  fibers: {}, runQueue: [], ops: {}, byCmd: {},
  causes: [], turnCause: null, sampleIdx: null, causeSeq: 0, acted: {},
  turnRef: null,
  L: null, opCount: 0,
  cancelConsumed: false, cancelled: false, lateCancel: false,
  rootExit: null, closing: false, closingTurn: false, violations: [],
  frozen: false, held: [], heldOk: [], deferred: [], inTurn: false,
  wrappers: {}, unconsumed: {}, aborted: {}, abortTime: {}, gone: {},
  draws: 0, warned1: false, warned2: {}, lastVisible: 0, over: false,
});

// ---- commands (§6's count) ----

// exec.turnRef names the turn whose work is running (HISTORY.md's
// TurnRef): set only for the length of one synchronous turn's work
// (applySample or startClosing) and null between steps, so it adds
// nothing to the state key.
/** Issue `cmd` for `fiber` (null for the executor) and trace it as an
 * `issue` event with `cause`, its IssueCause; returns its cmdIdx. */
export const issueCmd = (exec, io, cmd, fiber, cause) => {
  const idx = io.issue(cmd);
  if (cmd.c !== "cancelCall") exec.opCount += 1;
  io.emit({ t: "issue", fiber, cmdIdx: idx, cmd, cause });
  exec.lastVisible = io.now();
  return idx;
};

/** The cause of a command handler code starts in the current turn. */
export const byFiber = (exec) => ({ by: "fiber", turn: exec.turnRef });

/** The turn's own clock sample; `turn` names the turn taking it. */
export const issueSample = (exec, io, turn) => {
  const cmd = { c: "run", op: "sample" };
  const idx = issueCmd(exec, io, cmd, null, { by: "sample", turn });
  exec.sampleIdx = idx;
  exec.byCmd[idx] = { role: "sample" };
};

/** The first turn takes a sample before the root starts (§4). */
export const startAttempt = (exec, io) => {
  exec.lastVisible = io.now();
  exec.turnCause = { kind: "first" };
  exec.inTurn = true;
  io.emit({ t: "turn", cause: "first" });
  issueSample(exec, io, "first");
  exec.inTurn = false;
};

// ---- the race (§3, S4, M6) ----

const runKeys = (exec, op) => {
  const out = [];
  const live = op.status === "pending" || op.retained;
  if (!op.consumed && live) out.push(`r:${op.idx}`);
  const settledLocally = mutant(exec, "deadlineByLocalSettle") &&
    ["settled", "done"].includes(exec.wrappers[op.idx]?.state);
  const deadlineLive = op.deadlineIdx !== null && !op.deadlineConsumed &&
    !op.consumed && !op.dropped && !settledLocally;
  if (deadlineLive) out.push(`r:${op.deadlineIdx}`);
  return out;
};

const idWanted = (exec, op) =>
  !op.idArrived &&
  (op.send || !mutant(exec, "idsRacedLate") || op.mustCancel);

const callKeys = (exec, op) => {
  const out = [];
  if (idWanted(exec, op)) out.push(`i:${op.idx}`);
  const waiting = op.status === "pending" && !op.consumed;
  if (waiting && !op.send) out.push(`r:${op.idx}`);
  const attachLive = op.attachIdx !== null && !op.attachRetired;
  if (waiting && op.send && attachLive) out.push(`r:${op.attachIdx}`);
  return out;
};

const opKeys = (exec, op) => {
  if (op.kind === "run") return runKeys(exec, op);
  if (op.kind === "call") return callKeys(exec, op);
  const waiting = op.status === "pending" && !op.consumed;
  return waiting && op.idx !== null ? [`r:${op.idx}`] : [];
};

/** The members of the race the executor awaits, or null if it awaits
 * none. Every pending operation is a member (§3). */
export const raceMembers = (exec) => {
  if (exec.over) return null;
  const keys = Object.values(exec.ops).flatMap((op) => opKeys(exec, op));
  if (exec.sampleIdx !== null) keys.push(`r:${exec.sampleIdx}`);
  const members = keys.filter((key) => !exec.gone[key]);
  return members.length > 0 ? members : null;
};

// ---- aborts (§7.2, §7.3, C7, S18) ----

export const abortRun = (exec, io, op, cause) => {
  if (exec.aborted[op.idx]) return;
  exec.aborted[op.idx] = true;
  exec.abortTime[op.idx] = io.now();
  io.emit({ t: "abort", op: op.op, cause });
  io.abortSignal(op.idx);
};

/** The executor cancels a call. `cause` is { by: "release" } when a
 * release owes the cancel, or { by: "id" } when the call's id does; with
 * no id yet the cancel waits, and the id's arrival will owe it. */
export const cancelCallOp = (exec, io, op, cause) => {
  if (op.cancelIssued) return;
  if (!op.idArrived) {
    op.mustCancel = true;
    return;
  }
  op.cancelIssued = true;
  const cmd = { c: "cancelCall", target: op.idx, by: "executor" };
  issueCmd(exec, io, cmd, null, cause);
};

// C12; dropUnstarted is C12 off. AMBIGUOUS: a run whose result the race
// has already consumed (queued behind a sample) is not aborted again; §7.2
// says "aborts" without that condition.
const releaseRun = (exec, io, op) => {
  if (op.consumed) return;
  const unstarted = !exec.wrappers[op.idx];
  if (mutant(exec, "dropUnstarted") && unstarted) op.dropped = true;
  else op.retained = true;
  abortRun(exec, io, op, "interrupt");
};

// §3, C27, C29: a compensation send is never cancelled. The base model
// never issues the cancelCompensation mutant's cancel, so it gets the
// cause the base model records for an executor cancel owed by an id: the
// send's first id entry (ruling R3). With no id yet, the id's arrival
// owes it anyway.
const releaseCall = (exec, io, op) => {
  if (op.consumed) return;
  const cause = { by: "release", turn: exec.turnRef };
  if (!op.send) return cancelCallOp(exec, io, op, cause);
  op.attachRetired = true;
  if (!op.compensation) return cancelCallOp(exec, io, op, cause);
  if (mutant(exec, "cancelCompensation")) {
    cancelCallOp(exec, io, op, { by: "id", entryIdx: op.idEntry });
  }
};

/** A fiber stops awaiting or owning an operation (§3). `cause` is
 * "interrupt", "race" (a lost race) or "exit" (the fiber exited with the
 * operation started and not consumed, as a forked child is interrupted). */
export const releaseOp = (exec, io, op, cause) => {
  if (op.status !== "pending") return;
  op.status = "released";
  const turn = exec.turnRef;
  io.emit({ t: "release", fiber: op.fiber, op: op.op, cause, turn });
  if (op.kind === "run") releaseRun(exec, io, op);
  if (op.kind === "call") releaseCall(exec, io, op);
};
