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
    t.owesDeliver && !t.delivered && !t.latchIn]];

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
    // A deadline sleep or next link issued later is H1's misplacement,
    // not a missing command (H2), so the miss is held until it comes.
    h.dlOwed.forEach((run) => C.missed(`dl:${run}`, at));
    if (t.linkPrev !== null) C.missed(`ln:${t.linkPrev}`, at);
  }
  Object.assign(h, { relOwed: [], keep: [], raceOpen: [], raceLosers: {},
    closingOwed: [], dlOwed: [] });
  h.t = { ...t, work: false };
  if (h.prevIssue) h.prevIssue = { ...h.prevIssue, inWork: false };
};

// Terms, "Journal turns": the entries a journal turn may be caused by.
const isCause = (C, entry) => {
  if (entry?.e === 'cancel') return true;
  if (entry?.e !== 'notif' || entry.id || entry.retained) return false;
  const cmd = own(C.jin, entry.of) ?? null;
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

// Whether a journal turn's entry answers a command journalIn does not
// hold: only journalOut, at the attempt's end, says what that command is
// (de-21), and H's other half reads it there even where this attempt
// issued something else at that index (review mxv0g2vn-axsiar, R17).
const unseenCmd = (C, entry) => entry?.e === 'notif' && !entry.id
  && !has(C.jin, entry.of);

// H1's cause rule and H6's dropped rule for a journal turn's entry. For a
// command not seen yet, H1's rule is held as a condition on journalOut,
// with the operations released when the entry was consumed (a retained
// run's result is no cause).
const entryChecks = (C, e, entry) => {
  if (e.cause !== 'journal') return;
  if (unseenCmd(C, entry)) {
    C.cond('H1.cause', M.cause, e.pos, { kind: 'cause', of: entry.of,
      rel: entry.rel });
  } else if (!isCause(C, entry)) C.bad('H1.cause', M.cause, e.pos);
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
// The operations released so far, sorted.
const releasedNow = (h) => Object.keys(h.ops)
  .filter((op) => own(h.ops, op) === 'r').sort();

// A result's command as journalIn holds it; one journalIn does not hold is
// judged at the end, with the operations released by now (`rel`).
const summary = (C, entry) => {
  const id = isId(entry.value);
  const result = entry.e === 'notif' && !id;
  const run = own(C.jin, entry.of);
  const retained = result && run?.c === 'run'
    && own(C.h.ops, run.op) === 'r';
  const unseen = result && !run;
  return { e: entry.e, of: entry.of ?? null, id, retained,
    v: entry.value ?? null, ...(unseen ? { rel: releasedNow(C.h) } : {}) };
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
  C.consumed(e.entryIdx, e.pos);
};

// A call's result, or an attach's (its send's), completes it. The command
// a result answers is kept too, since the call or attach may be issued
// only after its result was consumed (hmon.issue.mjs completes it then).
const completes = (C, of) => {
  const { h } = C;
  h.resultsOf = add(h.resultsOf, of);
  const done = own(h.calls, of)?.c === 'call' ? of : own(h.attachOf, of);
  if (done !== undefined) h.completed = add(h.completed, done);
};

/**
 * A consume event: the open work closes; the entry is recorded. Only the
 * first consume of an index records an id or a completion: a later one of
 * the same entry owes nothing again (F4 of gate review mxmez3pn-u0kuph).
 */
export const onConsume = (C, e) => {
  closeWork(C, e.pos);
  const entry = e.entry;
  const s = summary(C, entry);
  const again = has(C.h.consumed, e.entryIdx);
  keep(C, e, s);
  if (again || entry.e !== 'notif') return;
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
// The op of a command not seen online is compared at the end (de-21).
const matchesEntry = (C, e, entry) => entry?.e === 'notif' && !entry.id
  && same(entry.v, e.value)
  && (cmdAt(C, entry.of) ?? { op: e.op }).op === e.op;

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
  if (match) {
    C.delivered(t.entry, e.pos, unseenCmd(C, entry) ? e.op : undefined);
  }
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
