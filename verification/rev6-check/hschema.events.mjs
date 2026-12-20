// H0's schema, part two (HISTORY.md at faa09b3, "Trace events"): one
// trace event, for a program that declares a given set of fibers. An
// event that names a fiber must name a declared one (H0), so the event
// schema is built once for each of the four sets of fiber ids the format
// allows and chosen by the program's declared fibers.

import { Schema } from 'effect';
import { Index, OpName, Cmd, Entry, Value, RootOutcome } from
  './hschema.base.mjs';
import { LISTED } from './hschema.values.mjs';

// The literals the format lists for event `t`'s field `field`.
const listed = (t, field) => Schema.Literals(LISTED[`event.${t}:${field}`]);

const ev = (t, fields = {}) => Schema.Struct({ t: Schema.Literal(t),
  ...fields });

/** The turn an event belongs to. */
const TurnRef = Schema.Union([Index, Schema.Literals(['first', 'local'])]);

const by = (b, fields) => Schema.Struct({ by: Schema.Literal(b), ...fields });

const IssueCause = Schema.Union([
  by('fiber', { turn: TurnRef }), by('deadline', { run: Index }),
  by('sample', { turn: TurnRef }), by('release', { turn: TurnRef }),
  by('id', { entryIdx: Index }), by('link', { prev: Index })]);

// A closure lifecycle event's op: an OpName, or a sample's "sample:<idx>".
const SampleName = Schema.String.check(
  Schema.isPattern(/^sample:(0|[1-9][0-9]*)$/));
const LifeOp = Schema.Union([OpName, SampleName]);

const life = (t, fields = {}) => ev(t, { op: LifeOp, cmdIdx: Index,
  ...fields });
const lifeOutcome = (t) => life(t, { outcome: listed(t, 'outcome') });

// A consume carries the journal entry it names, which is numbered with
// its index (HISTORY.md, "Trace events" and "Journal entries").
const carriesItsEntry = (e) => e.entry.idx === e.entryIdx;
const Consume = ev('consume', { entryIdx: Index, entry: Entry })
  .check(Schema.makeFilter(carriesItsEntry,
    { expected: 'a consume carrying the entry it names' }));

const notJournal = (cause) => cause !== 'journal';

// The events that name no fiber.
const FIBERLESS = [
  ev('sdkIssue', { cmdIdx: Index, cmd: Cmd, signalIdx: Index }),
  Consume,
  ev('sample', { cmdIdx: Index, reading: Schema.Int, trueTime: Schema.Int }),
  ev('abort', { op: OpName, cause: listed('abort', 'cause') }),
  ev('violation', { kind: listed('violation', 'kind') }),
  ev('freeze'),
  ev('warn', { which: listed('warn', 'which'), runs: Schema.Array(OpName),
    tick: Schema.Int }),
  ev('rootExit', { outcome: RootOutcome }),
  // A journal turn names its entry; the others name none.
  ev('turn', { cause: Schema.Literal('journal'), entryIdx: Index }),
  ev('turn', { cause: Schema.Literals(LISTED['event.turn:cause']
    .filter(notJournal)) }),
  life('wrapper'), life('enter'), life('refuse'), lifeOutcome('done'),
  lifeOutcome('settle'), lifeOutcome('propose')];

// The events that name a fiber, for the declared fibers `Fiber`.
const withFiber = (Fiber) => [
  ev('issue', { fiber: Schema.NullOr(Fiber), cmdIdx: Index, cmd: Cmd,
    cause: IssueCause }),
  ev('deliver', { fiber: Fiber, op: OpName, value: Value, turn: TurnRef }),
  ev('interrupt', { fiber: Fiber, cause: listed('interrupt', 'cause'),
    turn: TurnRef }),
  ev('clock', { fiber: Fiber, L: Schema.Int }),
  ev('draw', { fiber: Fiber, value: Schema.Number }),
  ev('release', { fiber: Fiber, op: OpName,
    cause: listed('release', 'cause'), turn: TurnRef })];

const fiberOf = (ids) => (ids.length ? Schema.Literals(ids) : Schema.Never);

const eventFor = (ids) =>
  Schema.Union([...withFiber(fiberOf(ids)), ...FIBERLESS]);

// The sets of fiber ids a program may declare, by their sorted join.
const SETS = [[], ['f0'], ['f1'], ['f0', 'f1']];
const BY_SET = new Map(SETS.map((ids) => [ids.join(','), eventFor(ids)]));

/**
 * The schema of a trace event for a program that declares the fibers
 * `ids` (each "f0" or "f1").
 */
export const eventSchema = (ids) =>
  BY_SET.get([...new Set(ids)].sort().join(','));
