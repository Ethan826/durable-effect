// The values HISTORY.md (at faa09b3) lists for the fields of the format,
// by "<place>:<field>", where an event's place is "event.<t>". H0's schema
// (hschema.base.mjs, hschema.events.mjs) decodes each such field against
// its list, and agreement.test.mjs changes a field only to another value
// of its list (R17), so the decode and the mutations read one table.

const OUTCOME4 = ['ok', 'terminal', 'retryable', 'aborted'];

/** The values the format lists for each field, by place and field. */
export const LISTED = {
  'event.interrupt:cause': ['cancel', 'race', 'timeout', 'closing', 'exit'],
  'event.release:cause': ['interrupt', 'race', 'exit'],
  'event.abort:cause': ['interrupt', 'deadline', 'ended'],
  'event.turn:cause': ['journal', 'local', 'first'],
  'event.violation:kind': ['blocked', 'refusedAtClosing', 'foreign',
    'overflow', 'other'],
  'event.warn:which': [1, 2], 'event.done:outcome': OUTCOME4,
  'event.settle:outcome': OUTCOME4,
  'event.propose:outcome': ['ok', 'terminal', 'retryable'],
  'end:kind': ['output', 'suspended', 'ended', 'crashed', 'killed', 'retry'],
  'end:detail': ['mismatch'],
  'outcome:kind': ['success', 'terminal', 'cancelled', 'defect'],
  'cmd:c': ['run', 'sleep', 'call', 'send', 'attach', 'cancelCall'],
  'cmd:by': ['executor', 'sdk'],
  'cause:by': ['fiber', 'deadline', 'sample', 'release', 'id', 'link'],
  'entry:e': ['cmd', 'notif', 'cancel', 'output'],
  'effect:settled': OUTCOME4, 'child:kind': ['call', 'send'],
  'fiber:id': ['f0', 'f1'],
  'stmt:behaviour': ['ok', 'terminal', 'retryable', 'honour', 'ignoreOk',
    'ignoreRetryable', 'mapAbort'],
  'stmt:ms': [0, 1, 2, 3], 'stmt:result': ['ok', 'terminal'],
  'stmt:kind': ['terminal', 'retryable'], 'stmt:deadline': [1, 2],
};

/** The fields whose values are journal indices. */
export const INDEX_FIELDS = ['cmdIdx', 'entryIdx', 'of', 'idx', 'target',
  'prev', 'run', 'signalIdx', 'viaCmd'];

/** The fields whose values are booleans. */
export const BOOLEAN_FIELDS = ['daemon', 'signalAbortedAtEntry',
  'cancelled', 'killed', 'entered'];

// ------------------------------------------------ the fields of a history

// Values a field may also take: null or absent where the format allows,
// and a root exit's retryable outcome.
const ALSO = { 'end:detail': [undefined], 'effect:settled': [null],
  'effect:entered': [null], 'outcome:kind': ['retryable'] };
const VALUES = [{ ok: 'ok' }, { terminal: 'aborted' },
  { invocationId: 'inv-1' }];
// The values that come from the history itself (`ctx`): its fibers, its
// operations, its journal's indices and its trace's positions.
const FROM_HISTORY = {
  turn: (ctx) => ['first', 'local', ...ctx.idxs],
  fiber: (ctx, where) => [...ctx.fibers,
    ...(where === 'event.issue' ? [null] : [])],
  op: (ctx) => ctx.ops,
  value: (ctx, where) => (['entry', 'event.deliver'].includes(where)
    ? VALUES : null),
  at: (ctx, where) => (where === 'end' ? ctx.ats : null),
};
const valuesFor = (ctx, where, k) => {
  const key = `${where}:${k}`;
  // Entry kinds require different fields; the entry mutation rebuilds them.
  if (key === 'entry:e') return null;
  if (INDEX_FIELDS.includes(k)) return ctx.idxs;
  if (BOOLEAN_FIELDS.includes(k)) return [true, false, ...ALSO[key] ?? []];
  if (LISTED[key]) return [...LISTED[key], ...ALSO[key] ?? []];
  return Object.hasOwn(FROM_HISTORY, k) ? FROM_HISTORY[k](ctx, where) : null;
};

const range = (n) => [...Array(n).keys()];
const stmtsIn = (body) => body.flatMap((st) => [st,
  ...stmtsIn([...st.body ?? [], ...st.finalizer ?? []])]);
const opsOf = (st) => st.ops ?? (st.op ? [st.op] : []);
const contextOf = (h) => {
  const len = (key) => Math.max(...h.attempts.map((a) => a[key].length));
  const ops = h.program.fibers.flatMap((f) => stmtsIn(f.body)).flatMap(opsOf);
  return { fibers: h.program.fibers.map((f) => f.id),
    idxs: range(len('journalOut') + 1), ats: [-1, ...range(len('trace'))],
    ops: [...new Set([...ops, 'sample', 'deadline', 'undeclared'])] };
};

// A nested object is placed by its field, a list's items by TAG.
const TAG = { fibers: 'fiber', body: 'stmt', finalizer: 'stmt',
  journalOut: 'entry', effects: 'effect', children: 'child',
  attempts: 'attempt' };
const placeOf = (k, x) => (k === 'trace' ? `event.${x.t}` : TAG[k] ?? k);
const listSlots = (ctx, k, list, path = k) => list.flatMap((x, i) => {
  const at = `${path}.${i}`;
  if (x && typeof x === 'object') return slotsIn(ctx, x, placeOf(k, x), at);
  return ['ops', 'runs'].includes(k) ? [[list, i, ctx.ops, at]] : [];
});
const fieldSlots = (ctx, obj, where, path) => (k) => {
  const v = obj[k];
  const at = path ? `${path}.${k}` : k;
  if (Array.isArray(v)) return listSlots(ctx, k, v, at);
  const values = valuesFor(ctx, where, k);
  if (values) return [[obj, k, values, at]];
  return v && typeof v === 'object' ? slotsIn(ctx, v, k, at) : [];
};
const slotsIn = (ctx, obj, where, path = '') => {
  const extra = where === 'end' && !('detail' in obj) ? ['detail'] : [];
  return [...Object.keys(obj), ...extra]
    .flatMap(fieldSlots(ctx, obj, where, path));
};
const JOURNALS = new Set(['journalIn', 'journalOut']);
const notJournal = ([k]) => !JOURNALS.has(k);
const withoutJournals = (a) => Object.fromEntries(Object.entries(a)
  .filter(notJournal));

/**
 * Every field of history `h` whose values the format lists, as [object,
 * field, values, path], with the values it may take there (an index any
 * of the journal's, a fiber or operation any of the program's). The
 * persisted journal is given once, as the last attempt's journalOut,
 * which holds every other journal as a prefix (HISTORY.md, "Attempt").
 */
export const listedFields = (h) => {
  const ctx = contextOf(h);
  // The copies hold no listed field of their own: every one lies in an
  // object they share with `h`.
  const bare = { ...h, attempts: h.attempts.map(withoutJournals) };
  return [...slotsIn(ctx, bare, 'history'),
    ...listSlots(ctx, 'journalOut', h.attempts.at(-1).journalOut)];
};
