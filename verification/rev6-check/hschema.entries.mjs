// Entry variants are constructed from the fields in HISTORY.md.
import { LISTED } from './hschema.values.mjs';
import { pick } from './hschema.swaps.mjs';

const BUILD = {
  cmd: (idx) => ({ e: 'cmd', idx, cmd: { c: 'run', op: 'sample' } }),
  notif: (idx) => ({ e: 'notif', idx, of: 0, value: { ok: null } }),
  cancel: (idx) => ({ e: 'cancel', idx }),
  output: (idx) => ({ e: 'output', idx, outcome: { kind: 'success' } }),
};

const otherEntry = (entry, n) => {
  const different = (kind) => kind !== entry.e;
  const kind = pick(LISTED['entry:e'].filter(different), n);
  return BUILD[kind](entry.idx);
};

const isConsume = (e) => e.t === 'consume';
const consumes = (a) => a.trace.filter(isConsume);
const replaceEverywhere = (h, replacement) => {
  const replaceJournal = (j) => {
    if (replacement.idx < j.length) j[replacement.idx] = replacement;
  };
  const replaceConsume = (e) => {
    if (e.entryIdx === replacement.idx) e.entry = replacement;
  };
  const replaceAttempt = (a) => {
    replaceJournal(a.journalIn);
    replaceJournal(a.journalOut);
    consumes(a).forEach(replaceConsume);
  };
  h.attempts.forEach(replaceAttempt);
};

/** Replace one persisted entry everywhere, or one consume's own entry. */
export const changeEntry = (h, _a, r) => {
  const journal = h.attempts.at(-1).journalOut;
  const events = h.attempts.flatMap(consumes);
  if (events.length && (r.k % 2 || !journal.length)) {
    const event = pick(events, r.p);
    event.entry = otherEntry(event.entry, r.v);
  } else if (journal.length) {
    replaceEverywhere(h, otherEntry(pick(journal, r.p), r.v));
  }
};
