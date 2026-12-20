// H0's schema, part one (HISTORY.md at faa09b3, sections "Program",
// "Invocation", "Journal entries", "Effects" and "Children"): the program,
// journal entries, commands, values and outcomes, as Effect Schemas. The
// trace events are in hschema.events.mjs; hschema.mjs joins the parts into
// the history and the stream's items. Every scalar has the type the format
// gives it, and the decoders reject keys the format does not list.

import { Schema } from 'effect';
import { LISTED } from './hschema.values.mjs';

// The literals the format lists for field `key` ("<place>:<field>").
const listed = (key) => Schema.Literals(LISTED[key]);

/** A non-negative integer: an index, a count or a tick. */
export const Index = Schema.Int.check(Schema.isGreaterThanOrEqualTo(0));

// H0: an OpName is not the name of a property of Object.prototype, so a
// table keyed by operation name never meets an inherited entry. Of those
// names, only `constructor` matches the pattern.
const INHERITED = new Set(Object.getOwnPropertyNames(Object.prototype));
const notInherited = (name) => !INHERITED.has(name);

/** OpName, as H0 states it: /^[a-z][a-z0-9]*$/, and no inherited name. */
export const OpName = Schema.String.check(
  Schema.isPattern(/^[a-z][a-z0-9]*$/),
  Schema.makeFilter(notInherited, { expected: 'an OpName' }));

/** A fiber id the format lists. */
export const FiberId = listed('fiber:id');

const ENDS_OK = LISTED['outcome:kind'];

const outcomeOf = (kinds) => Schema.Struct({ kind: Schema.Literals(kinds),
  detail: Schema.optionalKey(Schema.String) });

/** An invocation's outcome. */
export const Outcome = outcomeOf(ENDS_OK);

/** The outcome a rootExit reports: a retryable failure is allowed there. */
export const RootOutcome = outcomeOf([...ENDS_OK, 'retryable']);

/** A notification's value. */
export const Value = Schema.Union([
  Schema.Struct({ ok: Schema.Unknown }),
  Schema.Struct({ terminal: Schema.String }),
  Schema.Struct({ invocationId: Schema.String })]);

const cmd = (c, fields) => Schema.Struct({ c: Schema.Literal(c), ...fields });

/** A journaled command. "sample" and "deadline" match OpName's pattern. */
export const Cmd = Schema.Union([
  cmd('run', { op: OpName }),
  cmd('sleep', { op: OpName, ms: Index }),
  cmd('call', { op: OpName }),
  cmd('send', { op: OpName, key: Schema.String }),
  cmd('attach', { op: OpName, target: Schema.String }),
  cmd('cancelCall', { target: Index, by: listed('cmd:by') })]);

const entry = (e, fields) => Schema.Struct({ e: Schema.Literal(e),
  idx: Index, ...fields });

/** A journal entry. */
export const Entry = Schema.Union([
  entry('cmd', { cmd: Cmd }),
  entry('notif', { of: Index, value: Value }),
  entry('cancel', {}),
  entry('output', { outcome: Outcome })]);

// "Entries are numbered in journal order": entry k has idx k.
const numbered = (entries) => entries.every((x, k) => x.idx === k);

/** A journal: its entries, numbered in journal order. */
export const Journal = Schema.Array(Entry).check(Schema.makeFilter(numbered,
  { expected: 'entries numbered in journal order' }));

const stmt = (s, fields = {}) => Schema.Struct({ s: Schema.Literal(s),
  ...fields });

// The statements whose bodies hold statements, decoded lazily.
const Body = Schema.Array(Schema.suspend(() => Stmt));

/** A statement of a fiber's body. */
export const Stmt = Schema.Union([
  stmt('run', { op: OpName, behaviour: listed('stmt:behaviour'),
    deadline: Schema.optionalKey(listed('stmt:deadline')) }),
  stmt('sleep', { op: OpName, ms: listed('stmt:ms') }),
  stmt('call', { op: OpName, result: listed('stmt:result') }),
  stmt('await', { op: OpName }),
  stmt('race', { ops: Schema.Tuple([OpName, OpName]) }),
  stmt('fork', { fiber: Schema.Literal('f1') }),
  stmt('uninterruptible', { body: Body }),
  stmt('ensuring', { body: Body, finalizer: Body }),
  stmt('clock'), stmt('draw'), stmt('return'),
  stmt('fail', { kind: listed('stmt:kind') })]);

const Fiber = Schema.Struct({ id: FiberId, daemon: Schema.Boolean,
  body: Body });

// The fibers a statement forks, and those its bodies fork.
const forksOf = (st) => [...(st.s === 'fork' ? [st.fiber] : []),
  ...[...(st.body ?? []), ...(st.finalizer ?? [])].flatMap(forksOf)];

// H0: every fiber the program forks is one it declares.
const forksDeclared = (program) => {
  const ids = program.fibers.map((f) => f.id);
  return program.fibers.flatMap((f) => f.body).flatMap(forksOf)
    .every((id) => ids.includes(id));
};

const STARTS = new Set(['run', 'sleep', 'call']);
const startsOf = (st) => [...(STARTS.has(st.s) ? [st.op] : []),
  ...[...(st.body ?? []), ...(st.finalizer ?? [])].flatMap(startsOf)];

// H0: an OpName is "unique per program text": no two statements that
// start an operation share one.
const namesUnique = (program) => {
  const ops = program.fibers.flatMap((f) => f.body).flatMap(startsOf);
  return new Set(ops).size === ops.length;
};

/** The program as written. */
export const Program = Schema.Struct({ fibers: Schema.Array(Fiber) })
  .check(Schema.makeFilter(forksDeclared,
    { expected: 'a program that declares every fiber it forks' }),
  Schema.makeFilter(namesUnique,
    { expected: 'a program whose operations have distinct names' }));

const Settled = listed('effect:settled');

/** One closure execution's record. */
export const Effect = Schema.Struct({ op: OpName, attempt: Index,
  entered: Schema.NullOr(Schema.Boolean),
  signalAbortedAtEntry: Schema.Boolean, settled: Schema.NullOr(Settled) });

/** A child invocation. */
export const Child = Schema.Struct({ key: Schema.NullOr(Schema.String),
  viaCmd: Index, attempt: Index, kind: listed('child:kind'),
  ran: Index, cancelled: Schema.Boolean, killed: Schema.Boolean });

/** An attempt's end. */
export const End = Schema.Struct({ kind: listed('end:kind'), at: Schema.Int,
  detail: Schema.optionalKey(listed('end:detail')) });
