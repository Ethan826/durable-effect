// H0, shape (owner ruling R30): H's input domain is histories that decode
// against HISTORY.md's format. H0 is checked first; a history that fails
// it fails H with a message naming H0 and the field, and the other rules
// may assume decoded input. It reads the values the format lists for the
// fields below, the fibers the program declares, and the program's
// operation names. Shares no code with the model or the monitors.

import { fail, earliest } from './hrule.index.mjs';

// The values HISTORY.md lists ("Trace events", "Attempt").
const EVENTS = new Set(['issue', 'sdkIssue', 'consume', 'sample', 'deliver',
  'interrupt', 'abort', 'clock', 'draw', 'violation', 'freeze', 'warn',
  'rootExit', 'turn', 'release', 'wrapper', 'enter', 'refuse', 'done',
  'settle', 'propose']);
const ISSUE_CAUSES = new Set(['fiber', 'deadline', 'sample', 'release',
  'id', 'link']);
const INTERRUPT_CAUSES = new Set(['cancel', 'race', 'timeout', 'closing',
  'exit']);
const RELEASE_CAUSES = new Set(['interrupt', 'race', 'exit']);
const TURN_CAUSES = new Set(['journal', 'local', 'first']);
const ENDS = new Set(['output', 'suspended', 'ended', 'crashed', 'killed',
  'retry']);
const FIBER_EVENTS = new Set(['issue', 'deliver', 'interrupt', 'release',
  'clock', 'draw']);
// OpName, as R30 restricts it: no name an object inherits.
const OP_NAME = /^[a-z][a-z0-9]*$/;

const MSG = {
  name: 'H0: program operation name outside the format',
  fiber: 'H0: event names a fiber the program does not declare',
  event: 'H0: event type outside the format',
  issue: 'H0: issue cause outside the format',
  interrupt: 'H0: interrupt cause outside the format',
  release: 'H0: release cause outside the format',
  turn: 'H0: turn cause outside the format',
  end: 'H0: end kind outside the format',
};

// The operation names a statement mentions, and those of its bodies.
const opNames = (st) => [
  ...(st.op !== undefined ? [st.op] : []),
  ...(st.s === 'race' ? st.ops ?? [] : []),
  ...[...(st.body ?? []), ...(st.finalizer ?? [])].flatMap(opNames)];

// The fibers a statement forks, and those its bodies fork.
const forks = (st) => [...(st.s === 'fork' ? [st.fiber] : []),
  ...[...(st.body ?? []), ...(st.finalizer ?? [])].flatMap(forks)];

// The program: every OpName matches, every forked fiber is declared.
const programShape = (I) => {
  const stmts = I.P.program.fibers.flatMap((f) => f.body);
  const named = stmts.flatMap(opNames);
  if (!named.every((op) => typeof op === 'string' && OP_NAME.test(op))) {
    return fail(MSG.name, -1);
  }
  const forked = stmts.flatMap(forks);
  return forked.every((f) => I.P.fibers.has(f)) ? null : fail(MSG.fiber, -1);
};

// Whether an issue's cause is listed. An issue with no cause is left to
// the fields rule (§4.1), so H0 accepts it here.
const issueCauseOk = (e) => {
  const by = e.cause?.by;
  return by === undefined || ISSUE_CAUSES.has(by);
};

const listed = (values) => (e) => values.has(e.cause);

// For each event type whose cause the format lists: the test of that
// cause, and the message when it fails. Keyed by an event type that
// EVENTS has already admitted, so no inherited key can match.
const CAUSE_RULES = new Map([
  ['issue', { ok: issueCauseOk, msg: MSG.issue }],
  ['interrupt', { ok: listed(INTERRUPT_CAUSES), msg: MSG.interrupt }],
  ['release', { ok: listed(RELEASE_CAUSES), msg: MSG.release }],
  ['turn', { ok: listed(TURN_CAUSES), msg: MSG.turn }],
]);

// A cause or kind the format does not list for this event, if any.
const valueMsg = (e) => {
  if (!EVENTS.has(e.t)) return MSG.event;
  const rule = CAUSE_RULES.get(e.t);
  return rule === undefined || rule.ok(e) ? null : rule.msg;
};

// An event's fiber: declared, or null on an executor's issue.
const fiberOk = (I, e) => !FIBER_EVENTS.has(e.t) || I.P.fibers.has(e.fiber)
  || (e.t === 'issue' && e.fiber === null);

const eventShape = (I) => (e) => {
  const msg = valueMsg(e) ?? (fiberOk(I, e) ? null : MSG.fiber);
  return msg ? fail(msg, e.pos) : null;
};

const endShape = (I) => {
  const { kind, detail } = I.att.end;
  const ok = ENDS.has(kind) && [undefined, 'mismatch'].includes(detail);
  return ok ? null : fail(MSG.end, Infinity);
};

/** H0: the history decodes against HISTORY.md's format (R30). */
export const shape = (I) => programShape(I)
  ?? earliest([...I.ev.map(eventShape(I)), endShape(I)]);
