// Observe decoded changes independently of the generator's choice of slot.
import { isDeepStrictEqual as equal } from 'node:util';
import { historyFailure } from './hschema.mjs';

const KINDS = ['cmd', 'notif', 'cancel', 'output'];
const targets = (from) => {
  const different = (to) => to !== from;
  const label = (to) => `${from} -> ${to}`;
  return KINDS.filter(different).map(label);
};

/** Every ordered pair of distinct kinds, and a consume-only replacement. */
export const ENTRY_LABELS = [...KINDS.flatMap(targets), 'consume entry'];

const journal = (h) => h.attempts.at(-1).journalOut;
const attemptJournals = (a) => [a.journalIn, a.journalOut];
const journals = (h) => h.attempts.flatMap(attemptJournals);
const trace = (a) => a.trace;
const isConsume = (e) => e.t === 'consume';
const consumes = (h) => h.attempts.flatMap(trace).filter(isConsume);
const changedAt = (after) => (before, i) => !equal(before, after[i]);

const journalsAgree = (before, after, entry) => {
  const atIndex = (e) => e.idx === entry.idx ? entry : e;
  const revised = (j) => j.map(atIndex);
  return equal(journals(before).map(revised), journals(after));
};
const consumesAgree = (before, after, entry) => {
  const reviseConsume = (e) => e.entryIdx === entry.idx
    ? { ...e, entry } : e;
  return equal(consumes(before).map(reviseConsume), consumes(after));
};
const persistedLabel = (before, after) => {
  const old = journal(before).find(changedAt(journal(after)));
  if (!old) return null;
  const next = journal(after)[old.idx];
  if (!next || next.idx !== old.idx || next.e === old.e) return null;
  if (!journalsAgree(before, after, next)) return null;
  if (!consumesAgree(before, after, next)) return null;
  return `${old.e} -> ${next.e}`;
};

const consumeLabel = (before, after) => {
  if (!equal(journals(before), journals(after))) return null;
  const old = consumes(before);
  const next = consumes(after);
  const changed = old.filter(changedAt(next));
  if (changed.length !== 1 || old.length !== next.length) return null;
  const a = changed[0];
  const b = next[old.indexOf(a)];
  return equal({ ...a, entry: b.entry }, b) && a.entry.idx === b.entry.idx
    && !equal(a.entry, b.entry) ? 'consume entry' : null;
};

/** The entry mutation witnessed by two decoded histories, or null. */
export const entryLabel = (before, after) => {
  if (historyFailure(after) || equal(before, after)) return null;
  return persistedLabel(before, after) ?? consumeLabel(before, after);
};
