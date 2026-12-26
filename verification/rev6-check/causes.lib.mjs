// causes.lib.mjs: the two comparisons of causes.check.mjs (task de-19),
// as pure functions of histories. It imports nothing.
// fieldProblem: every `issue` has a `cause`, every `deliver`, `interrupt`
// and `release` a `turn`, and every turn named exists in that attempt.
// It does not derive causes again; check H does that (de-20).
// diffProblem: with those fields removed, a history equals its baseline
// but for two allowed differences. An `interrupt` the baseline labels
// `closing` or `cancel` may carry `exit` when it interrupts a non-daemon
// child as its parent's body ends. An attempt that ends with detail
// "mismatch" may hold one more `issue`, as its last event, with End.at
// moved by one, if its command differs from the journal's at its cmdIdx.

const show = (value) => JSON.stringify(value);

// ---- the fields are present ----

const TURNED = new Set(["deliver", "interrupt", "release"]);
const CAUSE_FIELD = { fiber: "turn", deadline: "run", sample: "turn",
  release: "turn", id: "entryIdx", link: "prev" };

const isTurn = (event) => event.t === "turn";
const turnRef = (event) =>
  event.cause === "journal" ? event.entryIdx : event.cause;
const turnsOf = (trace) => new Set(trace.filter(isTurn).map(turnRef));

const causeProblem = (cause, turns) => {
  const field = cause ? CAUSE_FIELD[cause.by] : undefined;
  if (!field || cause[field] === undefined) return `bad cause ${show(cause)}`;
  if (field === "turn" && !turns.has(cause.turn)) {
    return `cause names no turn: ${show(cause)}`;
  }
  return null;
};

const eventProblem = (event, turns) => {
  if (event.t === "issue") return causeProblem(event.cause, turns);
  if (!TURNED.has(event.t)) return null;
  return turns.has(event.turn) ? null : `turn ${show(event.turn)} absent`;
};

/** The first missing or dangling field in a history, or null. */
export const fieldProblem = (history) => {
  for (const attempt of history.attempts) {
    const turns = turnsOf(attempt.trace);
    for (const [i, event] of attempt.trace.entries()) {
      const problem = eventProblem(event, turns);
      if (problem) return `attempt ${attempt.n} event ${i}: ${problem}`;
    }
  }
  return null;
};

/** An `issue` of the executor's own cancelCall. */
export const isExecutorCancel = (e) => e.t === "issue" &&
  e.fiber === null && e.cmd.c === "cancelCall";

/** The first wrong field on a mutant path, or null: fieldProblem, and,
 * when `spec.cancel` is given, every executor cancel carries exactly that
 * cause (review mxkt0yck, F2). */
export const mutantPathProblem = (spec, history) => {
  const problem = fieldProblem(history);
  if (problem || !spec.cancel) return problem;
  const cancels = history.attempts
    .flatMap((a) => a.trace).filter(isExecutorCancel);
  const wrong = cancels.find((e) => show(e.cause) !== show(spec.cancel));
  if (cancels.length === 0) return "no executor cancel";
  return wrong ? `executor cancel's cause ${show(wrong.cause)}` : null;
};

// ---- equal to the baseline but for the allowed differences ----

/** An event without de-19's new field. */
export const strip = (event) => {
  if (event.t === "issue") {
    const { cause: _cause, ...rest } = event;
    return rest;
  }
  if (!TURNED.has(event.t)) return event;
  const { turn: _turn, ...rest } = event;
  return rest;
};

const isChild = (program, id) => program.fibers.some((f) =>
  f.id === id && id !== "f0" && !f.daemon);
const isLocal = (e) => e.t === "turn" && e.cause === "local";
const rootActs = (e) => e.fiber === "f0" &&
  !(e.t === "release" && e.cause === "exit");

// The parent's body has ended: closing's turn has not begun, and the root
// does nothing afterwards but release with cause exit.
const parentDone = (trace, i) =>
  !trace.slice(0, i).some(isLocal) && !trace.slice(i + 1).some(rootActs);

const exitAllowed = (program, trace, old, i) =>
  trace[i].t === "interrupt" && trace[i].cause === "exit" &&
  old[i] !== undefined && old[i].t === "interrupt" &&
  old[i].fiber === trace[i].fiber &&
  ["closing", "cancel"].includes(old[i].cause) &&
  isChild(program, trace[i].fiber) && parentDone(trace, i);

// The issue mismatches the journal: a replayed slot holding another
// command (review mxku80g5, N2).
const mismatches = (attempt, event) => {
  const entry = attempt.journalIn[event.cmdIdx];
  return entry?.e === "cmd" && show(entry.cmd) !== show(event.cmd);
};

const dropMismatchIssue = (attempt, base, trace) => {
  const last = trace.length - 1;
  const extra = attempt.end.detail === "mismatch" &&
    trace.length === base.trace.length + 1 &&
    trace[last].t === "issue" && attempt.end.at === last &&
    mismatches(attempt, trace[last]);
  if (!extra) return { trace, end: attempt.end };
  return { trace: trace.slice(0, -1),
    end: { ...attempt.end, at: attempt.end.at - 1 } };
};

const normalAttempt = (program, attempt, base) => {
  const raw = attempt.trace.map(strip);
  const { trace, end } = base ? dropMismatchIssue(attempt, base, raw)
    : { trace: raw, end: attempt.end };
  const old = base ? base.trace : [];
  const relabel = (e, i) => exitAllowed(program, trace, old, i)
    ? { ...e, cause: old[i].cause } : e;
  return { ...attempt, trace: trace.map(relabel), end };
};

const normalized = (history, base) => ({ ...history,
  attempts: history.attempts.map((attempt, k) =>
    normalAttempt(history.program, attempt, base.attempts[k])) });

const firstEventDiff = (k, got, want) => {
  const n = Math.max(got.trace.length, want.trace.length);
  for (let i = 0; i < n; i += 1) {
    if (show(got.trace[i]) === show(want.trace[i])) continue;
    return `attempt ${k} event ${i}: got ${show(got.trace[i])}, ` +
      `baseline ${show(want.trace[i])}`;
  }
  const rest = (a) => show({ ...a, trace: a.trace.length });
  return `attempt ${k}: ${rest(got)} vs baseline ${rest(want)}`;
};

/** The first difference from the baseline after the allowances, or
 * null. */
export const diffProblem = (history, base) => {
  const got = normalized(history, base);
  if (show(got) === show(base)) return null;
  const n = Math.max(got.attempts.length, base.attempts.length);
  for (let k = 0; k < n; k += 1) {
    const [a, b] = [got.attempts[k], base.attempts[k]];
    if (!a || !b) return `attempt ${k} is in only one history`;
    if (show(a) !== show(b)) return firstEventDiff(k, a, b);
  }
  return `invocation: ${show({ ...got, attempts: n })} vs baseline ` +
    `${show({ ...base, attempts: n })}`;
};
