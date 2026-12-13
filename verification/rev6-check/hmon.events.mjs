// The H monitor's steps for turn, consume, sample and deliver events, and
// the obligations a turn's work owes when it closes (Terms, "Obligations
// inside a turn"). `C` is the step's context, as in hmon.issue.mjs.

import { same, add, put, own, has, isId, holdKey, cmdAt, holds, heldBy,
  useEarly, M } from './hmon.base.mjs';
import { consumeId } from './hmon.ids.mjs';

const OP_CMDS = new Set(['run', 'sleep', 'call', 'send', 'attach']);

// The obligations of the open work, each a [rule, message, owed] triple.
const owedInWork = (h, t) => [
  ['H4.sameTurn', M.sameTurn, h.keep.length > 0],
  ['H5.race', M.racePair, h.raceOpen.length > 0],
  ['H5.closing', M.closingMissing,
    t.cause === 'local' && h.closingOwed.length > 0],
  ['H6.owed', M.deliverMissing,
    t.owesDeliver && !t.delivered && !t.latchIn],
  ['H2.link', M.linkMissing, t.linkPrev !== null],
  ['H2.deadline', M.deadlineMissing, h.dlOwed.length > 0]];

// A release's cancel still owed when its work closes is missed; where its
// id is not yet settled as the journal's first, only if it proves so.
const relMissed = (C, at) => C.h.relOwed.forEach((ob) => {
  if (ob.ks === null) C.bad('H3.release', M.missing, at);
  else C.cond('H3.release', M.missing, at, { of: ob.target, ks: ob.ks,
    when: 'in' });
});

/**
 * The open work closes at `at` (a position, or the end): each obligation
 * still open fails unless the attempt stopped in that work (`stops`).
 */
export const closeWork = (C, at, stops = false) => {
  const { h, bad } = C;
  const t = h.t;
  if (!t?.work) return;
  if (!t.frozen && !stops) {
    relMissed(C, at);
    owedInWork(h, t).filter(([, , owed]) => owed)
      .forEach(([rule, msg]) => bad(rule, msg, at));
  }
  Object.assign(h, { relOwed: [], keep: [], raceOpen: [], closingOwed: [],
    dlOwed: [] });
  h.t = { ...t, work: false };
  if (h.prevIssue) h.prevIssue = { ...h.prevIssue, inWork: false };
};

// Terms, "Journal turns": the entries a journal turn may be caused by.
const isCause = (C, entry) => {
  if (entry?.e === 'cancel') return true;
  if (entry?.e !== 'notif' || entry.id || entry.retained) return false;
  const cmd = cmdAt(C, entry.of);
  return !!cmd && OP_CMDS.has(cmd.c) && has(C.P.ops, cmd.op);
};

// M1, as H6 cites it: a turn for a result whose holder had released its
// operation (F7).
const droppedResult = (C, entry) => {
  if (entry?.e !== 'notif' || entry.id) return false;
  return own(C.h.ops, cmdAt(C, entry.of)?.op) === 'r';
};

// H1: no first or journal turn once closing is latched; closing's one
// local turn comes after the latch.
const latchChecks = (C, e) => {
  const { h, bad } = C;
  const local = e.cause === 'local';
  if (!local && h.latched) bad('H1.latch', M.latch, e.pos);
  if (local && (h.localSeen || !h.latched)) bad('H1.local', M.local, e.pos);
};

// H1's cause rule and H6's dropped rule for a journal turn's entry.
const entryChecks = (C, e, entry) => {
  if (e.cause !== 'journal') return;
  if (!isCause(C, entry)) C.bad('H1.cause', M.cause, e.pos);
  if (droppedResult(C, entry)) C.bad('H6.dropped', M.dropped, e.pos);
};

// Closing's local turn: the fibers it must interrupt are those holding an
// operation, but for one that already had its exit interrupt (R21).
const openLocal = (C) => {
  const { h, P } = C;
  h.localSeen = true;
  h.closingOwed = Object.keys(P.fib).filter((f) => heldBy(C, f).length
    && !h.exitInts.includes(f)).sort();
};

const newTurn = (e, entry, isK1) => {
  const notif = entry?.e === 'notif';
  return { ref: (e.cause === 'journal' ? e.entryIdx : e.cause) ?? null,
    cause: e.cause ?? null, entry: entry ? e.entryIdx : null,
    entryOf: notif ? entry.of : null, result: notif && !entry.id, isK1,
    need: e.cause !== 'local', sIdx: null, sampled: false,
    work: e.cause === 'local', frozen: false, latchIn: false,
    delivered: false, owesDeliver: false, linkPrev: null };
};

/** A turn event: the open work closes, and a new turn begins. */
export const onTurn = (C, e) => {
  const { h } = C;
  closeWork(C, e.pos);
  if (h.t?.need) h.needOrphan = true;
  const entry = e.cause === 'journal'
    ? own(h.consumed, e.entryIdx) ?? null : null;
  latchChecks(C, e);
  entryChecks(C, e, entry);
  const isK1 = entry?.e === 'cancel' && h.k1 === null;
  if (isK1) h.k1 = e.entryIdx;
  if (e.cause === 'local') openLocal(C);
  h.t = newTurn(e, entry, isK1);
};

// What the state keeps of a consumed entry; the end compares its kind,
// command and value with journalOut's entry (F1).
const summary = (C, entry) => {
  const id = isId(entry.value);
  const run = cmdAt(C, entry.of);
  const retained = entry.e === 'notif' && !id && run?.c === 'run'
    && own(C.h.ops, run.op) === 'r';
  return { e: entry.e ?? null, of: entry.of ?? null, id, retained,
    v: entry.value ?? null };
};

const sameEntry = (x, y) => x.e === y.e && x.of === y.of && same(x.v, y.v);

// The first consume of an index is kept, and its position noted for the
// end's comparison with the journal; a later one must carry the same.
const keep = (C, e, s) => {
  const { h } = C;
  if (has(h.consumed, e.entryIdx)) {
    if (!sameEntry(own(h.consumed, e.entryIdx), s)) {
      C.bad('H1.consume', M.consume, e.pos);
    }
    return;
  }
  h.consumed = put(h.consumed, e.entryIdx, s);
  if (e.entry !== undefined) C.consumed(e.entryIdx, e.pos);
};

// A call's result, or an attach's (its send's), completes it.
const completes = (C, of) => {
  const { h } = C;
  const done = own(h.calls, of)?.c === 'call' ? of : own(h.attachOf, of);
  if (done !== undefined) h.completed = add(h.completed, done);
};

/** A consume event: the open work closes; the entry is recorded. */
export const onConsume = (C, e) => {
  closeWork(C, e.pos);
  const entry = e.entry ?? {};
  const s = summary(C, entry);
  keep(C, e, s);
  if (entry.e !== 'notif') return;
  if (s.id) consumeId(C, entry.of, e.entryIdx);
  else completes(C, entry.of);
};

const ownsSample = (t, e) => !!t && t.cause !== 'local'
  && t.sIdx === e.cmdIdx && !t.sampled;

/** A sample event: it opens the work of the turn that issued it (C19). */
export const onSample = (C, e) => {
  const { h } = C;
  const t = h.t;
  if (!ownsSample(t, e)) { C.bad('H1.sampleOwner', M.owner, e.pos); return; }
  const early = t.entryOf !== null && h.linkEarly.includes(t.entryOf);
  const linkPrev = early && !h.linkPrevs.includes(t.entryOf)
    ? t.entryOf : null;
  h.t = { ...t, sampled: true, work: true, owesDeliver: t.result && !early,
    linkPrev };
  if (t.isK1) h.k1Started = true;
};

// A delivery carries its turn's entry: a result, its value and its op.
const matchesEntry = (C, e, entry) => entry?.e === 'notif' && !entry.id
  && same(entry.v, e.value) && cmdAt(C, entry.of)?.op === e.op;

const deliveryMsg = (C, e, t, match) => {
  const { h } = C;
  if (!match) return M.deliverEntry;
  const unheld = !holds(C, e.fiber, e.op) && has(h.ops, e.op)
    && !has(h.early, e.op);
  if (unheld) return M.deliverHolder;
  return t.delivered ? M.deliverTwice : null;
};

// The match of a delivery with its turn's entry, then its holder. The
// journal's entry N is compared at the attempt's end (F4), for the
// deliveries within the cut only (R1).
const deliverEntry = (C, e, t) => {
  const entry = own(C.h.consumed, t.entry);
  const match = matchesEntry(C, e, entry);
  const msg = deliveryMsg(C, e, t, match);
  if (msg) C.bad('H6.deliver', msg, e.pos);
  if (C.h.linkEarly.includes(entry?.of)) {
    C.bad('H6.link', M.deliverLink, e.pos);
  }
  if (match) C.delivered(t.entry, e.pos);
};

/** A deliver event (H6). */
export const onDeliver = (C, e) => {
  const { h } = C;
  if (h.latched) C.bad('H6.latch', M.latched, e.pos);
  const t = h.t;
  if (t?.work && t.cause === 'journal') deliverEntry(C, e, t);
  else C.bad('H6.deliver', M.deliverTurn, e.pos);
  useEarly(C, e, 'H6.deliver', M.deliverHolder);
  if (own(h.ops, e.op) !== 'r') h.ops = put(h.ops, e.op, 'd');
  if (t) h.t = { ...h.t, delivered: true };
  h.deliveredTo = add(h.deliveredTo, holdKey(e.fiber, e.op));
};
