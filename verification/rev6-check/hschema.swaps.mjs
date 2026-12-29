// The fields agreement.test.mjs may change (R17, review mxv3tajo-lzwp5b
// F2): every field whose values the format lists (hschema.values.mjs), an
// event's kind `t` and a statement's kind `s`. A kind changes only to
// another that H0's schema decodes with the same fields, such as a
// wrapper to a refuse, so the mutant is built valid rather than filtered.
// A consume's entryIdx changes to an index of the journal, and the consume
// then carries that entry, as the format requires. A history's stream, and
// the history a stream in the format's order gives back, are here too.

import { Schema, Result } from 'effect';
import { Stmt } from './hschema.base.mjs';
import { eventSchema } from './hschema.events.mjs';
import { listedFields } from './hschema.values.mjs';

// The kinds the format lists for a trace event and for a statement.
const EVENT_KINDS = ['issue', 'deliver', 'interrupt', 'clock', 'draw',
  'release', 'sdkIssue', 'consume', 'sample', 'abort', 'violation',
  'freeze', 'warn', 'rootExit', 'turn', 'wrapper', 'enter', 'refuse',
  'done', 'settle', 'propose'];
const STMT_KINDS = ['run', 'sleep', 'call', 'await', 'race', 'fork',
  'uninterruptible', 'ensuring', 'clock', 'draw', 'return', 'fail'];

const attemptItems = (att) => [
  { s: 'attemptStart', n: att.n, journalIn: att.journalIn },
  ...att.trace.map((event) => ({ s: 'event', event })),
  { s: 'attemptEnd', end: att.end, journalOut: att.journalOut,
    effects: att.effects }];

/** History `h` as the event stream HISTORY.md's last section defines. */
export const streamOf = (h) => [{ s: 'program', program: h.program },
  ...h.attempts.flatMap(attemptItems),
  { s: 'invocationEnd', outcome: h.outcome, children: h.children }];

const addItem = (atts, it) => {
  if (it.s === 'attemptStart') {
    return [...atts, { n: it.n, journalIn: it.journalIn, trace: [] }];
  }
  if (it.s === 'event') atts.at(-1).trace.push(it.event);
  else Object.assign(atts.at(-1), { end: it.end, journalOut: it.journalOut,
    effects: it.effects });
  return atts;
};

/** The history a stream in the format's order gives back. */
export const historyOf = (s) => ({ program: s[0].program,
  outcome: s.at(-1).outcome, attempts: s.slice(1, -1).reduce(addItem, []),
  children: s.at(-1).children });

/** Item `n` of `list`, counted round. */
export const pick = (list, n) => list[n % list.length];

/** Sets field `k` of `obj` to another of `values`; undefined deletes it. */
export const setOther = (obj, k, values, n) => {
  const others = values.filter((x) => x !== obj[k]);
  if (!others.length) return;
  const v = pick(others, n);
  if (v === undefined) delete obj[k]; else obj[k] = v;
};

// The changes review mxv3tajo-lzwp5b F2 found missing, by field, so that
// the run can show it made each of them.
const COVERS = { t: 'event t', s: 'statement s',
  entryIdx: 'consume entryIdx' };

/** The labels a slot of each change F2 asked for carries. */
export const COVER_LABELS = Object.values(COVERS);

const OPTIONS = { onExcessProperty: 'error' };
const decodes = (schema) => {
  const run = Schema.decodeUnknownResult(schema, OPTIONS);
  return (x) => Result.isSuccess(run(x));
};
const stmtDecodes = decodes(Stmt);

// The kinds `obj` decodes as under `ok`, its own first; a slot only when
// there is another.
const kindSlot = (obj, key, kinds, ok, at) => {
  const fits = (kind) => kind !== obj[key] && ok({ ...obj, [key]: kind });
  const others = kinds.filter(fits);
  const values = [obj[key], ...others];
  return others.length ? [[obj, key, values, `${at}.${key}`, null,
    COVERS[key]]] : [];
};

const stmtsIn = (body, path) => body.flatMap((st, i) => [[st, `${path}.${i}`],
  ...stmtsIn(st.body ?? [], `${path}.${i}.body`),
  ...stmtsIn(st.finalizer ?? [], `${path}.${i}.finalizer`)]);
const fiberStmts = (f, k) => stmtsIn(f.body, `program.fibers.${k}.body`);
const stmtSlot = ([st, at]) => kindSlot(st, 's', STMT_KINDS, stmtDecodes, at);

const eventSlots = (h) => {
  const ok = decodes(eventSchema(h.program.fibers.map((f) => f.id)));
  const ofAttempt = (a, k) => a.trace.flatMap((e, i) =>
    kindSlot(e, 't', EVENT_KINDS, ok, `attempts.${k}.trace.${i}`));
  return h.attempts.flatMap(ofAttempt);
};

// A consume's entryIdx: any index the persisted journal holds, and the
// consume then carries that entry.
const isConsumeIdx = ([obj, key]) => obj.t === 'consume'
  && key === 'entryIdx';
const consumeSlot = (journal) => ([obj, key, , at]) => {
  const carry = () => {
    obj.entry = structuredClone(journal.find((x) => x.idx === obj.entryIdx));
  };
  return [obj, key, journal.map((x) => x.idx), at, carry, COVERS[key]];
};

/**
 * Every field of history `h` that agreement.test.mjs may change, as
 * [object, field, values, path, then, label], where `then`, if given, is
 * run after the change to keep what the format ties to the field, and
 * `label` is one of COVER_LABELS, if the slot makes such a change.
 */
export const mutableFields = (h) => {
  const journal = h.attempts.at(-1).journalOut;
  const listed = listedFields(h)
    .map((slot) => (isConsumeIdx(slot) ? consumeSlot(journal)(slot) : slot));
  return [...listed, ...h.program.fibers.flatMap(fiberStmts)
    .flatMap(stmtSlot), ...eventSlots(h)];
};
