// The sweep of de-24, ruling 2. Over every distinct history that every
// predicate accepts, it breaks HISTORY.md's rule for commands ("Journal
// entries") once per mutant, for each `issue` and `sdkIssue` up to end.at:
// - `index`: the event's cmdIdx set to 99, an index with no entry;
// - `event`: one field of the event's cmd changed;
// - `entry`: one field of its command's entry changed, in every journal
//   that holds the entry.
// S2's predicate and its monitor must each reject every mutant that
// decodes. The values are the coordinator's probe's, and each must differ
// from the value it replaces.
//
// One object is often used twice in these histories: an event's cmd is
// also its entry's cmd, and a whole event is also another attempt's event.
// structuredClone keeps them shared, so a mutant replaces the one event,
// or the entry in each journal, with a changed copy, and the sweep checks
// that nothing else changed.

import { isDeepStrictEqual } from 'node:util';
import { predicates } from './predicates.mjs';
import { monitors } from './monitors.mjs';
import { historyFailure } from './hschema.mjs';
import { streamOf } from './hschema.swaps.mjs';

const ISSUERS = new Set(['issue', 'sdkIssue']);
const S2_CHECK = predicates.find((p) => p.id === 'S2').check;
const S2_MONITOR = monitors.find((m) => m.id === 'S2');

const decodes = (h) => historyFailure(h) === null;
const acceptedByAll = (h) => predicates.every((p) => p.check(h) === null);
const isKept = ([, h]) => decodes(h) && acceptedByAll(h);
const isNew = (kept, [, h]) =>
  !kept.some(([, k]) => isDeepStrictEqual(k, h));
const addDistinct = (kept, row) => (isNew(kept, row) ? [...kept, row] : kept);

/** The distinct histories that every predicate accepts, by first name. */
export const acceptedHistories = (rows) =>
  rows.filter(isKept).reduce(addDistinct, []);

// Another value for each field a command can have but its kind, `c`.
const OTHER = {
  op: () => 'zz9',
  ms: (v) => (v === 1 ? 2 : 1),
  target: (v, cmd) => (cmd.c === 'cancelCall' ? 0 : `${v}x`),
  key: (v) => `x${v}`,
  by: (v) => (v === 'sdk' ? 'executor' : 'sdk'),
};
const changedCmd = (cmd, k) => ({ ...cmd, [k]: OTHER[k](cmd[k], cmd) });
const notKind = (k) => k !== 'c';
const known = (k) => Object.hasOwn(OTHER, k);
const fieldsOf = (cmd) => Object.keys(cmd).filter(notKind).filter(known);
const unknownIn = (cmd) => Object.keys(cmd).filter(notKind)
  .filter((k) => !known(k));

// Each issue and sdkIssue up to end.at, with its attempt and position.
const issuersOf = (h) => h.attempts.flatMap((att, a) => att.trace
  .slice(0, att.end.at + 1)
  .flatMap((e, pos) => (ISSUERS.has(e.t) ? [{ a, pos, e }] : [])));

const entryOf = (h, { a, e }) => h.attempts[a].journalOut
  .find((x) => x.idx === e.cmdIdx && x.e === 'cmd') ?? null;

const withEvent = (h, { a, pos }, next) => {
  const c = structuredClone(h);
  c.attempts[a].trace[pos] = next;
  return c;
};

const swapIn = (entry, next) => (j) => j.forEach((x, k) => {
  if (isDeepStrictEqual(x, entry)) j[k] = next;
});
const withEntry = (h, entry, next) => {
  const c = structuredClone(h);
  const swap = swapIn(entry, next);
  c.attempts.forEach((att) => { swap(att.journalIn); swap(att.journalOut); });
  return c;
};

// A mutant is { kind, field, before, after, h }: before and after are the
// event or entry changed, and h the mutant history.
const withCmdField = (x, k) => ({ ...x, cmd: changedCmd(x.cmd, k) });
const eventMutant = (h, at) => (k) => ({ kind: 'event', field: k,
  before: at.e, after: withCmdField(at.e, k),
  h: withEvent(h, at, withCmdField(at.e, k)) });
const entryMutant = (h, entry) => (k) => ({ kind: 'entry', field: k,
  before: entry, after: withCmdField(entry, k),
  h: withEntry(h, entry, withCmdField(entry, k)) });
const indexMutant = (h, at) => ({ kind: 'index', field: 'cmdIdx',
  before: at.e, after: { ...at.e, cmdIdx: 99 },
  h: withEvent(h, at, { ...at.e, cmdIdx: 99 }) });

// The mutants of one issue or sdkIssue `at`.
const mutantsOf = (h, at) => {
  const entry = entryOf(h, at);
  const ofEntry = entry ? fieldsOf(entry.cmd).map(entryMutant(h, entry)) : [];
  return [indexMutant(h, at), ...fieldsOf(at.e.cmd).map(eventMutant(h, at)),
    ...ofEntry];
};

// Whether every event of `orig` but the one an event mutant replaces is
// unchanged in mutant `m`.
const otherEventsKept = (orig, m, at) => {
  const replaced = (a, pos) => m.kind !== 'entry' && at.a === a
    && at.pos === pos;
  const keptIn = (att, a) => {
    const mine = m.h.attempts[a].trace;
    const kept = (x, pos) => replaced(a, pos)
      || isDeepStrictEqual(x, mine[pos]);
    return mine.length === att.trace.length && att.trace.every(kept);
  };
  return orig.attempts.every(keptIn);
};

// Whether the mutant history itself breaks the rule at the mutated event:
// read there, not from `before` and `after`, so a generator that misses a
// journal is caught. An `index` event has no entry at all; for the other
// kinds the event's cmd differs from the cmd entry at its cmdIdx.
const hasIndex = (journal, idx) => journal.some((x) => x.idx === idx);
const breaksRule = (m, at) => {
  const event = m.h.attempts[at.a].trace[at.pos];
  if (m.kind === 'index') {
    return !hasIndex(m.h.attempts[at.a].journalOut, event.cmdIdx);
  }
  const entry = entryOf(m.h, { a: at.a, e: event });
  return entry !== null && !isDeepStrictEqual(entry.cmd, event.cmd);
};

// Whether each journal of the mutant is the original's with, for an
// `entry` mutant, every copy of the old entry replaced by the new one, and
// nothing else changed.
const expectedEntry = (m) => (x) =>
  (m.kind === 'entry' && isDeepStrictEqual(x, m.before) ? m.after : x);
const sameJournal = (m) => (orig, mine) => {
  const want = orig.map(expectedEntry(m));
  const kept = (x, k) => isDeepStrictEqual(x, mine[k]);
  return want.length === mine.length && want.every(kept);
};
const journalsAsExpected = (orig, m) => {
  const same = sameJournal(m);
  const keptIn = (att, a) => same(att.journalIn, m.h.attempts[a].journalIn)
    && same(att.journalOut, m.h.attempts[a].journalOut);
  return orig.attempts.every(keptIn);
};

const monitorVerdict = (h) => S2_MONITOR.verdict(streamOf(h)
  .reduce(S2_MONITOR.step, S2_MONITOR.init()));

// The problems with mutant `m`: a change that is no change, in the values
// or in the mutant history, a change elsewhere, or an acceptance by S2's
// predicate or monitor.
const problemsOf = (label, orig, m, at) => {
  const out = [];
  if (isDeepStrictEqual(m.before, m.after)) out.push(`${label}: no change`);
  if (!breaksRule(m, at)) out.push(`${label}: the event keeps the rule`);
  if (!journalsAsExpected(orig, m)) {
    out.push(`${label}: journals not changed as intended`);
  }
  if (!otherEventsKept(orig, m, at)) {
    out.push(`${label} changes another event`);
  }
  if (!decodes(m.h)) return { out, decoded: false };
  if (S2_CHECK(m.h) === null) out.push(`S2's predicate accepts ${label}`);
  if (monitorVerdict(m.h) === null) out.push(`S2's monitor accepts ${label}`);
  return { out, decoded: true };
};

// A field the sweep has no other value for is a problem, not a skip.
const unknownFields = (name, at) => {
  const entry = at.e.cmd ? [at.e.cmd] : [];
  return entry.flatMap(unknownIn)
    .map((k) => `${name} event ${at.pos}: no other value for ${k}`);
};

/**
 * Runs the sweep over `rows` ([name, history]). Returns the number of
 * mutants that decode, by kind and event type (counted per event and
 * field, duplicates kept), and the problems found.
 */
export const sweepS2 = (rows) => {
  const counts = {};
  const problems = [];
  const judge = (name, h, at) => (m) => {
    const label = `${name} attempt ${at.a} event ${at.pos} ${m.kind}`
      + ` ${m.field}`;
    const r = problemsOf(label, h, m, at);
    problems.push(...r.out);
    const key = `${m.kind} ${at.e.t}`;
    if (r.decoded) counts[key] = (counts[key] ?? 0) + 1;
  };
  const visit = ([name, h]) => issuersOf(h).forEach((at) => {
    problems.push(...unknownFields(name, at));
    mutantsOf(h, at).forEach(judge(name, h, at));
  });
  acceptedHistories(rows).forEach(visit);
  return { counts, problems };
};
