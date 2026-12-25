// HISTORY.md defines a call's owner, its completion and its recorded id
// "in this attempt", so each attempt is judged on its own trace. Each
// rule below names the trace position where S15 first fails there; the
// earliest position in the first failing attempt is the one reported.

/** The S15 failure messages, by the rule that gives each. */
export const MSG = Object.freeze({
  missed: "interrupted fiber's call not cancelled",
  nonCall: 'executor cancelled a non-call',
  compensation: 'executor cancelled a compensation',
  completed: 'executor cancelled a completed call',
  held: 'executor cancelled a call of a fiber it did not interrupt',
  reached: "a cancelled call's result reached a fiber",
  became: "a child's 409 became a cancellation",
});

// A position no event has: the thing it marks never happens.
const NEVER = Infinity;
const has = (o, k) => o !== null && typeof o === 'object'
  && Object.hasOwn(o, k);
// The first position after `from` whose event passes `test`, else NEVER.
const indexAfter = (trace, from, test) => {
  const k = trace.slice(from + 1).findIndex(test);
  return k < 0 ? NEVER : from + 1 + k;
};
const firstOr = (trace, test) => indexAfter(trace, -1, test);
// The last position before `to` whose event passes `test`, else -1.
const indexBefore = (trace, to, test) => trace.slice(0, to)
  .findLastIndex(test);
const positions = (trace, test) => {
  const where = (e, k) => (test(e) ? [k] : []);
  return trace.flatMap(where);
};

const isIssue = (e, c) => e.t === 'issue' && e.cmd.c === c;
const STARTS = new Set(['call', 'send']);
const startsCall = (e) => e.t === 'issue' && STARTS.has(e.cmd.c)
  && e.cause.by === 'fiber';
const isExecutorCancel = (e) => isIssue(e, 'cancelCall')
  && e.cmd.by === 'executor';
const isConsume = (e) => e.t === 'consume';
const isNotif = (e) => isConsume(e) && e.entry.e === 'notif';
const isIdValue = (v) => has(v, 'invocationId');
const is409 = (v) => has(v, 'terminal') && v.terminal === '409';
const isFreeze = (e) => e.t === 'freeze';
const notDone = (e) => e.t !== 'done';
// "A turn's work ... ends at the first later consume or turn event".
const endsWork = (e) => isConsume(e) || e.t === 'turn';
const startsWork = (e) => e.t === 'sample'
  || (e.t === 'turn' && e.cause === 'local');
const workAt = (trace, pos) => {
  const open = indexBefore(trace, pos, startsWork);
  return open >= indexBefore(trace, pos, endsWork) ? open : -1;
};
const isCancelInterrupt = (e) => e.t === 'interrupt' && e.cause === 'cancel';
const isCancelledExit = (e) => e.t === 'rootExit'
  && e.outcome.kind === 'cancelled';

const attachOf = ({ op, key }) => (e) => isIssue(e, 'attach')
  && e.cmd.op === op && e.cmd.target === key;
const isIdEntryOf = (cmdIdx) => (x) => x.e === 'notif' && x.of === cmdIdx
  && isIdValue(x.value);
const consumes = (entryIdx) => (e) => isConsume(e)
  && e.entryIdx === entryIdx;
// "Completed": a non-id notif of the call, or of the send's attach.
const resultOf = (cmdIdx) => (e) => isNotif(e)
  && e.entry.of === cmdIdx && !isIdValue(e.entry.value);
const releaseOf = (op, fiber) => (e) => e.t === 'release' && e.op === op
  && e.fiber === fiber;
const deliverOf = (op) => (e) => e.t === 'deliver' && e.op === op;

// "Stops": an end other than output or suspended, or a mismatch.
const stopsAtEnd = (end) => end.detail === 'mismatch'
  || (end.kind !== 'output' && end.kind !== 'suspended');
const numbered = (x) => [x.idx, x];
const consumed = (e) => [e.entryIdx, e.entry];

const attemptOf = ({ trace, end, n, journalOut }) => {
  const entries = new Map([...journalOut.map(numbered),
    ...trace.filter(isConsume).map(consumed)]);
  // K1: "the first turn in the attempt whose cause is a cancel entry".
  const isK1 = (e) => e.t === 'turn' && e.cause === 'journal'
    && entries.get(e.entryIdx)?.e === 'cancel';
  return { trace, n, entries, stops: stopsAtEnd(end),
    output: end.kind === 'output', k1: firstOr(trace, isK1),
    freeze: firstOr(trace, isFreeze) };
};

// The trace records the command issued, even on a replay mismatch.
const cancelOf = (cmdIdx) => (e) => isExecutorCancel(e)
  && e.cmd.target === cmdIdx;

// "Recorded": the race consumed the first id notif of the call, in
// journal order, with no freeze before that consume.
const recordedAt = (A, cmdIdx) => {
  const matches = isIdEntryOf(cmdIdx);
  let first = NEVER;
  for (const x of A.entries.values()) {
    if (matches(x)) first = Math.min(first, x.idx);
  }
  const at = firstOr(A.trace, consumes(first));
  return at < A.freeze ? at : NEVER;
};

// A call or send a fiber issued at `pos`, and where in the trace its
// Terms are met: completed, recorded, released (NEVER when not). Each
// is a fact of "this attempt", wherever it lies relative to the issue.
const callOf = (A) => (pos) => {
  const e = A.trace[pos];
  // "A send itself has no result other than its id": its attach's is.
  const resultCmd = e.cmd.c === 'call' ? e.cmdIdx
    : A.trace.find(attachOf(e.cmd))?.cmdIdx;
  return { cmdIdx: e.cmdIdx, op: e.cmd.op, resultCmd,
    // "Compensation": a send issued in K1's work or a later turn's.
    compensation: e.cmd.c === 'send' && workAt(A.trace, pos) >= A.k1,
    recorded: recordedAt(A, e.cmdIdx),
    done: firstOr(A.trace, resultOf(resultCmd)),
    released: firstOr(A.trace, releaseOf(e.cmd.op, e.fiber)),
    cancels: positions(A.trace, cancelOf(e.cmdIdx)) };
};

const fault = (A, pos, msg, what) => {
  const at = Math.min(pos, A.trace.length);
  return { at, msg, detail: { attempt: A.n, at, ...what } };
};
const about = (c) => ({ op: c.op, cmdIdx: c.cmdIdx });

// A cancel is owed for a call, or a send that is no compensation, that
// its owner released before it completed.
const owes = (c) => c.released < NEVER && !c.compensation
  && !(c.done < c.released);

// Id recorded at the release: the cancel comes "after the release and
// within the same turn's work". "Obligations inside a turn": it is also
// met if the attempt stops in that work, or at its end, before it.
const releaseRule = (A, c) => {
  const open = workAt(A.trace, c.released);
  if (open < 0) return [fault(A, c.released, MSG.missed, about(c))];
  const close = indexAfter(A.trace, c.released, endsWork);
  const inTime = (p) => p > c.released && p < close;
  if (c.cancels.some(inTime)) return [];
  const froze = A.trace.slice(open, close).some(isFreeze);
  const stopped = froze || (close === NEVER && A.stops);
  return stopped ? [] : [fault(A, close, MSG.missed, about(c))];
};

// Id recorded after the release: the cancel "is the next trace event
// after that consume, apart from done events. Only the attempt stopping
// ... directly after the consume ... excuses its absence."
const idRule = (A, c) => {
  const next = indexAfter(A.trace, c.recorded, notDone);
  const e = A.trace[next];
  const met = e === undefined ? A.stops
    : isFreeze(e) || cancelOf(c.cmdIdx)(e);
  return met ? [] : [fault(A, next, MSG.missed, about(c))];
};

// "At an output end: every call, and every send that is not a
// compensation, that its owner released in the attempt and that has not
// completed has its id recorded and an executor cancelCall for it".
const outputRule = (A, c) => {
  const met = c.recorded < NEVER && c.cancels.length > 0;
  const owed = A.output && c.done === NEVER;
  return owed && !met ? [fault(A, NEVER, MSG.missed, about(c))] : [];
};

const idDue = (c) => c.released < c.recorded && c.recorded < NEVER
  && !(c.done < c.recorded);

const missed = (A) => (c) => {
  if (!owes(c)) return [];
  const atRelease = c.recorded < c.released ? releaseRule(A, c) : [];
  const atId = idDue(c) ? idRule(A, c) : [];
  return [...atRelease, ...atId, ...outputRule(A, c)];
};

const cancelMsg = (c, p) => {
  if (c === undefined) return MSG.nonCall;
  if (c.compensation) return MSG.compensation;
  if (c.done < p) return MSG.completed;
  // A release can authorize only the first executor cancel.
  if (c.cancels[0] !== p) return MSG.held;
  return c.released < p && c.recorded < p ? null : MSG.held;
};

const cancelFault = (A, calls) => (p) => {
  const { target } = A.trace[p].cmd;
  const msg = cancelMsg(calls.get(target), p);
  return msg === null ? [] : [fault(A, p, msg, { target })];
};

// "The call's 409 result reaches no fiber": no result of a call reaches
// a fiber once the executor has cancelled it.
const reached = (A) => (c) => {
  const late = indexAfter(A.trace, c.cancels[0] ?? NEVER, deliverOf(c.op));
  return late < NEVER ? [fault(A, late, MSG.reached, about(c))] : [];
};

// "A child's 409 delivered to an awaiting fiber is a terminal failure of
// that call, not a cancellation": no 409's turn interrupts the root as a
// cancel, and the root exits cancelled only if a cancel interrupted it.
const child409 = (A, results) => (turn) => {
  const entry = A.entries.get(turn);
  return entry?.e === 'notif' && is409(entry.value)
    ? results.get(entry.of) : undefined;
};
const cancelledAfter409 = (trace, delivers409) => {
  const exit = trace.findIndex(isCancelledExit);
  if (exit < 0) return [];
  const before = trace.slice(0, exit);
  return before.some(delivers409) && !before.some(isCancelInterrupt)
    ? [exit] : [];
};
const became = (A, calls) => {
  const resultOp = (c) => [c.resultCmd, c.op];
  const childOp = child409(A, new Map(calls.map(resultOp)));
  const by409 = (e) => isCancelInterrupt(e) && childOp(e.turn) !== undefined;
  const delivers409 = (e) => e.t === 'deliver' && is409(e.value)
    && childOp(e.turn) === e.op;
  const fails = [...positions(A.trace, by409),
    ...cancelledAfter409(A.trace, delivers409)];
  const faultAt = (p) => fault(A, p, MSG.became, {});
  return fails.map(faultAt);
};

const byCmdIdx = (c) => [c.cmdIdx, c];
const faultsOf = (attempt) => {
  const A = attemptOf(attempt);
  const calls = positions(A.trace, startsCall).map(callOf(A));
  const cancels = positions(A.trace, isExecutorCancel);
  return [...calls.flatMap(missed(A)),
    ...cancels.flatMap(cancelFault(A, new Map(calls.map(byCmdIdx)))),
    ...calls.flatMap(reached(A)), ...became(A, calls)];
};
const earliest = (a, b) => (b.at < a.at ? b : a);
const any = (faults) => faults.length > 0;

/**
 * S15 on one decoded history: null when it holds, else the failure
 * earliest in the trace of the first attempt that fails, as
 * `{ msg, detail }`, `detail` naming the attempt and trace position.
 */
export const check = (history) => {
  const found = history.attempts.map(faultsOf).find(any);
  if (found === undefined) return null;
  const { msg, detail } = found.reduce(earliest);
  return { msg, detail };
};
