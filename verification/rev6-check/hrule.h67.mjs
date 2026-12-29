// H6, deliveries, and H7, order (HISTORY.md, "Why each event happened").
// Each rule compares a delivery with entry N's value and command in the
// journal and with the holder, and places a refused start against the
// latch; H7 compares names with trace order.

import { fail, earliest, same, isId, workAt, stopsIn, holds, cmdOf,
  causeEntry } from './hrule.index.mjs';
import { completesEarlyLink } from './hrule.h2.mjs';

const of = (I, t) => I.ev.filter((e) => e.t === t);
const issuedLater = (I, op, pos) => (I.times.get(op)?.anyIssue ?? -1) > pos;

/**
 * Closing latched: no result is delivered and no durable start is made
 * from then on (Terms, "Closing").
 */
export const latched = (I) => earliest(I.ev.map((e) => {
  const start = e.t === 'issue' && e.cause?.by === 'fiber';
  return (e.t === 'deliver' || start) && e.pos > I.latch
    ? fail('H6: delivery or start after closing latched', e.pos) : null;
}));

const entryOf = (I, w) => (w ? causeEntry(I, w) : null);

// A delivery carries its turn's entry: a result, its value, and the op of
// the command it belongs to (the send's op for an attach's result).
const carries = (I, e, entry) => entry?.e === 'notif' && !isId(entry.value)
  && same(entry.value, e.value) && cmdOf(I, entry.of)?.op === e.op;
// Entry N as the race consumed it, and as the journal holds it (F4).
const carriesEntryN = (I, e, w) => carries(I, e, entryOf(I, w))
  && carries(I, e, I.jmap.get(w.entryIdx));

const deliveryFailure = (I, e, k, all) => {
  const w = workAt(I, e.pos);
  if (w?.cause !== 'journal') return 'H6: delivery outside a journal turn';
  if (!carriesEntryN(I, e, w)) {
    return "H6: delivery does not match its turn's entry";
  }
  if (!holds(I, e.fiber, e.op, e.pos) && !issuedLater(I, e.op, e.pos)) {
    return 'H6: delivery to a fiber that does not hold the operation';
  }
  return all.slice(0, k).some((d) => workAt(I, d.pos) === w)
    ? 'H6: two deliveries in one turn' : null;
};

/** A delivery in journal turn N carries entry N, to its holder, once. */
export const deliver = (I) => earliest(of(I, 'deliver').map((e, k, all) => {
  const msg = deliveryFailure(I, e, k, all);
  return msg ? fail(msg, e.pos) : null;
}));

/** The completion of a link before the last is delivered to no fiber. */
export const link = (I) => earliest(of(I, 'deliver').map((e) =>
  (completesEarlyLink(I, entryOf(I, workAt(I, e.pos)))
    ? fail('H6: delivery of a sleep link before the last', e.pos) : null)));

// A journal turn for a result, once its sample is applied, delivers it,
// unless the attempt stops in its work or closing is latched there.
const owes = (I, t) => {
  const entry = entryOf(I, t);
  if (t.start === null || entry?.e !== 'notif' || isId(entry.value)) {
    return false;
  }
  return !completesEarlyLink(I, entry);
};

// Whether the operation of `entry` was released before `pos`, and not
// delivered before that release: its holder stopped awaiting it.
const releasedBefore = (I, entry, pos) => {
  const t = I.times.get(cmdOf(I, entry.of)?.op) ?? {};
  return t.release < pos && !(t.deliver < t.release);
};

/**
 * M1, as H6 cites it: a result whose holder stopped awaiting it gets no
 * turn, its sample applied or not (F7).
 */
export const dropped = (I) => earliest(I.turns.map((t) => {
  const entry = causeEntry(I, t);
  const result = entry?.e === 'notif' && !isId(entry.value);
  return result && releasedBefore(I, entry, t.pos)
    ? fail('H6: journal turn for a result its holder had released', t.pos)
    : null;
}));

/** H6's delivery obligation. */
export const owed = (I) => earliest(I.turns.filter((t) => owes(I, t))
  .map((t) => {
    const done = of(I, 'deliver').some((e) => workAt(I, e.pos) === t);
    const excused = stopsIn(I, t.start, t.end)
      || (I.latch >= t.start && I.latch < t.end);
    return done || excused
      ? null : fail('H6: journal turn did not deliver its entry', t.end);
  }));

// §8, C8: a refused start lies in closing's work, or in the latching
// turn's work after closing was latched.
const placedRefusal = (I, v) => {
  const w = workAt(I, v.pos);
  return w?.cause === 'local'
    || (v.pos > I.latch && !!w && w === workAt(I, I.latch));
};

/** Closing's refused start. */
export const refused = (I) => earliest(of(I, 'violation')
  .filter((v) => v.kind === 'refusedAtClosing').map((v) =>
    (placedRefusal(I, v) ? null
      : fail('H6: refused start outside closing', v.pos))));

/** H7: no release or delivery names an operation issued only later. */
export const order = (I) => earliest(I.ev.map((e) =>
  ((e.t === 'release' || e.t === 'deliver') && issuedLater(I, e.op, e.pos)
    ? fail('H7: operation used before its first issue', e.pos) : null)));
