// H0, shape (HISTORY.md at faa09b3, "Why each event happened", H0): the
// history decodes against the whole format. One Effect Schema describes
// it; the H predicate decodes the whole history with it before any rule
// reads a field, and the H monitor decodes each stream item with its
// parts as the item arrives. Both report the first path that fails, in
// the stream's order: the program, then each attempt's number and
// journalIn, its trace events, its end, journalOut and effects, and last
// the outcome and children. A failure's message gives that path.

import { Schema, SchemaIssue, Result } from 'effect';
import { Index, Journal, Outcome, Program, Effect, Child, End } from
  './hschema.base.mjs';
import { eventSchema } from './hschema.events.mjs';

const OPTIONS = { onExcessProperty: 'error' };
const format = SchemaIssue.makeFormatterStandardSchemaV1();

const firstPath = (issue) => format(issue).issues[0]?.path ?? [];

// A decoder that gives null when its input decodes, else the path of the
// first failure, below `prefix`.
const decoder = (schema) => {
  const run = Schema.decodeUnknownResult(schema, OPTIONS);
  return (input, prefix = []) => Result.match(run(input), {
    onSuccess: () => null,
    onFailure: (error) => [...prefix, ...firstPath(error.issue)],
  });
};

const START = { n: Index, journalIn: Journal };
const END = { end: End, journalOut: Journal, effects: Schema.Array(Effect) };
const FINAL = { outcome: Schema.NullOr(Outcome),
  children: Schema.Array(Child) };

// An attempt, its fields in the stream's order.
const attemptFor = (ids) => decoder(Schema.Struct({ ...START,
  trace: Schema.Array(eventSchema(ids)), ...END }));

const SETS = [[], ['f0'], ['f1'], ['f0', 'f1']];
const keyOf = (ids) => [...new Set(ids)].sort().join(',');
const ATTEMPT = new Map(SETS.map((ids) => [keyOf(ids), attemptFor(ids)]));
const EVENT = new Map(SETS.map((ids) =>
  [keyOf(ids), decoder(eventSchema(ids))]));

const programPath = decoder(Program);
// Each stream item whole: its kind, its fields and no other (review
// mxuzcp70-rd6nzt F2). An event item's event is decoded apart, so that its
// path is the trace position's.
const item = (s, fields) => decoder(Schema.Struct({ s: Schema.Literal(s),
  ...fields }));
const programItemPath = item('program', { program: Program });
const startPath = item('attemptStart', START);
const eventItemPath = item('event', { event: Schema.Unknown });
const endPath = item('attemptEnd', END);
const finalPath = item('invocationEnd', FINAL);
// The root's fields after its attempts, and no field the format omits; the
// program and attempts are decoded before it, part by part.
const rootPath = decoder(Schema.Struct({ program: Schema.Unknown,
  attempts: Schema.Unknown, ...FINAL }));

/** Whether a stream item or a history is an object that is no array. */
export const isRecord = (v) => v !== null && typeof v === 'object'
  && !Array.isArray(v);

const isObject = (v) => v !== null && typeof v === 'object';

// Whether two decoded JSON values are equal, field by field.
const sameJson = (a, b) => {
  if (a === b) return true;
  if (!isObject(a) || !isObject(b)) return false;
  if (Array.isArray(a) !== Array.isArray(b)) return false;
  const keys = Object.keys(a);
  const sameAt = (k) => Object.hasOwn(b, k) && sameJson(a[k], b[k]);
  return keys.length === Object.keys(b).length && keys.every(sameAt);
};

const differsIn = (out) => (x, i) => i >= out.length || !sameJson(x, out[i]);

// HISTORY.md, "Attempt": journalIn is a prefix of journalOut (review
// mxw08leq-tyoks6 F1: the H monitor read commands from journalIn where the
// predicate read journalOut). It fails at journalIn's first entry that
// journalOut does not hold at that place. Both journals have decoded.
const prefixFailure = (k, journalIn, journalOut) => {
  const at = journalIn.findIndex(differsIn(journalOut));
  return at < 0 ? null : ['attempts', k, 'journalIn', at];
};

/** H0's message for a failure at `path`. */
export const h0Message = (path) =>
  `H0: history does not decode at ${path.length ? path.join('.') : 'its root'}`;

/** The path at which a program fails to decode, else null. */
export const programFailure = (program) => programPath(program, ['program']);

// The first attempt that fails to decode, against declared fibers `ids`.
// Each is decoded only after those before it decoded, so a caller may read
// every attempt before the path (review mxuzcp70-rd6nzt F1). The prefix
// rule is judged last, after the attempt's fields, as the stream's
// attemptEnd item judges it.
const attemptsFailure = (attempts, ids) => {
  if (!Array.isArray(attempts)) return ['attempts'];
  const one = ATTEMPT.get(keyOf(ids));
  const fields = (att, k) => one(att, ['attempts', k])
    ?? prefixFailure(k, att.journalIn, att.journalOut);
  const next = (found, att, k) => found ?? fields(att, k);
  return attempts.reduce(next, null);
};

/**
 * The path at which a whole history first fails to decode, else null, in
 * the stream's order: the root is an object, then its program, then each
 * attempt against the fibers the program declares, then the rest of the
 * root. Several faults at once give the first of them.
 */
export const historyFailure = (history) => {
  if (!isRecord(history)) return [];
  const p = programFailure(history.program);
  if (p) return p;
  const ids = history.program.fibers.map((f) => f.id);
  return attemptsFailure(history.attempts, ids) ?? rootPath(history);
};

/** The stream's program item: its program, and no other field. */
export const programItemFailure = (x) => programItemPath(x);

/** The stream's attemptStart item `k`: its number and journalIn. */
export const startFailure = (k, x) => startPath(x, ['attempts', k]);

/**
 * The stream's event item at trace position `pos` of attempt `k`, for
 * declared fibers `ids`: the item's own fields, then its event.
 */
export const eventFailure = (ids, k, pos, x) => {
  const at = ['attempts', k, 'trace', pos];
  return eventItemPath(x, at) ?? EVENT.get(keyOf(ids))(x.event, at);
};

/**
 * The stream's attemptEnd item for attempt `k`, whose start item gave
 * `journalIn`: its fields, then journalIn as a prefix of its journalOut.
 */
export const endFailure = (k, x, journalIn) => endPath(x, ['attempts', k])
  ?? prefixFailure(k, journalIn, x.journalOut);

/** The stream's invocationEnd item: the outcome and children. */
export const finalFailure = (x) => finalPath(x);
