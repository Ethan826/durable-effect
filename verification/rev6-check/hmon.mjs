// The H monitor: the check H (HISTORY.md, "Why each event happened", H1
// to H7) read online, one event at a time, as a claim for monitors.mjs's
// frame. Written from HISTORY.md independently of the H predicate
// (hrule*.mjs), with which monitors.test.mjs compares it on every
// hand-built history. Its state is in hmon.base.mjs.

import { same, add, drop, put, own, has, holdKey, heldBy, failer,
  condFailer, holdMiss, dropMiss,
  earlyFailer, resolveEarly, noteDelivery, freshH, M }
  from './hmon.base.mjs';
import { onIssue } from './hmon.issue.mjs';
import { onTurn, onConsume, onSample, onDeliver } from './hmon.events.mjs';
import { onRelease } from './hmon.release.mjs';
import { startH, endH } from './hmon.end.mjs';
import { withShape } from './hmon.shape.mjs';

const TURN_FIELD = new Set(['deliver', 'interrupt', 'release']);
const FIBER_EVENTS = new Set(['deliver', 'interrupt', 'release', 'issue',
  'clock', 'draw']);
const HANDLER = new Set(['clock', 'draw', 'rootExit']);
const INTERRUPTS = new Set(['cancel', 'exit', 'closing']);

const isHandler = (e) => HANDLER.has(e.t)
  || (e.t === 'abort' && e.cause === 'interrupt');

// H1: an event with a turn field lies in that turn's work; a handler
// event lies in some turn's work.
const checkPlace = (C, e) => {
  const { h, bad } = C;
  const inNamed = h.t?.work && same(h.t.ref, e.turn);
  if (TURN_FIELD.has(e.t) && !inNamed) {
    bad('H1.place', M.place, e.pos);
  }
  if (isHandler(e) && !h.t?.work) bad('H1.place', M.handler, e.pos);
};

// H4's exit rule and H5's: no event of a fiber after its exit release, and
// no root event after an exit interrupt, but exit releases.
const checkExits = (C, e) => {
  const { h, P, bad } = C;
  const exitRelease = e.t === 'release' && e.cause === 'exit';
  if (FIBER_EVENTS.has(e.t) && h.exitRel.includes(e.fiber) && !exitRelease) {
    bad('H4.exit', M.exit, e.pos);
  }
  if (h.exitInts.length && e.fiber === P.root && !exitRelease) {
    bad('H5.exit', M.rootAfterExit, e.pos);
  }
};

// The owed id command is the next event but `done`s, unless the attempt
// stops there: whether this event is that command, or misses it.
const checkIdOwed = (C, e) => {
  const { h } = C;
  const none = { met: false, missed: false, ob: null };
  if (!h.idOwed || e.t === 'done') return none;
  const ob = h.idOwed;
  h.idOwed = null;
  if (e.t === 'freeze') return none;
  const met = e.t === 'issue' && e.fiber === ob.fiber
    && same(e.cause, { by: 'id', entryIdx: ob.entryIdx })
    && same(e.cmd, ob.cmd);
  return { met, missed: !met, ob };
};

// The id's obligation, met or missed. Where the id was not yet settled as
// the journal's first, a miss counts only if it proves first, and the
// command that met it is unowed if it does not (F2).
const settleId = (C, { met, missed, ob }) => {
  if (!ob || !(met || missed)) return;
  const at = { of: ob.of, ks: [ob.entryIdx] };
  if (missed && !ob.cond) C.bad('H3.id', M.missing, C.e.pos);
  else if (missed) C.cond('H3.id', M.missing, C.e.pos, { ...at, when: 'in' });
  else if (ob.cond) {
    C.cond('H3.extra', M.unowed, C.e.pos, { ...at, when: 'out' });
  }
};

const closingMsg = (C, e) => {
  const { h, P } = C;
  const may = (own(P.daemon, e.fiber) || h.violFirst)
    && !h.exitInts.includes(e.fiber);
  if (!(h.t?.work && h.t.cause === 'local' && may)) return M.closing;
  return h.closingInts.includes(e.fiber) ? M.closingTwice : null;
};

const exitMsg = (C, e) => {
  const { P } = C;
  const nonDaemon = has(P.daemon, e.fiber) && !own(P.daemon, e.fiber);
  if (e.fiber === P.root || !nonDaemon) return M.exitFiber;
  return C.h.exitInts.includes(e.fiber) ? M.exitTwice : null;
};

const cancelMsg = (C, e) => {
  const { h } = C;
  if (!(e.fiber === C.P.root && h.t?.isK1 && h.t.work)) return M.cancel;
  if (h.cancelSeen) return M.cancelTwice;
  return h.exitInts.length ? M.cancelAfterExit : null;
};

// The losers of the fiber's races won so far: for each race one of whose
// operations was delivered to the fiber, the other operation, sorted.
const losersNow = (C, fiber) => (own(C.P.fib, fiber)?.races ?? [])
  .flatMap((r) => r.filter((op, k) =>
    C.h.deliveredTo.includes(holdKey(fiber, r[1 - k]))))
  .sort();

const raceMsg = (C, e) => {
  const { h } = C;
  if (!losersNow(C, e.fiber).length) return M.raceWon;
  return h.t?.work && h.raceOpen.includes(e.fiber) ? M.racePair : null;
};

const INTERRUPT_MSG = { cancel: cancelMsg, exit: exitMsg,
  closing: closingMsg, race: raceMsg, timeout: () => M.timeout };

// What an interrupt's cause records.
const noteCause = (C, e) => {
  const { h } = C;
  if (e.cause === 'cancel') h.cancelSeen = true;
  if (e.cause === 'exit') h.exitInts = add(h.exitInts, e.fiber);
  if (e.cause === 'closing') {
    h.closingInts = add(h.closingInts, e.fiber);
    h.closingOwed = drop(h.closingOwed, e.fiber);
  }
  if (e.cause === 'race' && h.t?.work) {
    h.raceOpen = add(h.raceOpen, e.fiber);
    h.raceLosers = put(h.raceLosers, e.fiber, losersNow(C, e.fiber));
  }
};

// An interruption (Terms), and what it owes (H4's same-turn rule).
const noteInterrupted = (C, e) => {
  const { h } = C;
  if (!INTERRUPTS.has(e.cause)) return;
  h.interrupted = add(h.interrupted, e.fiber);
  if (own(C.P.fib, e.fiber)?.region || !h.t?.work) return;
  heldBy(C, e.fiber).forEach((op) => {
    h.keep = add(h.keep, holdKey(e.fiber, op));
  });
};

/** An interrupt event (H5). */
const onInterrupt = (C, e) => {
  const msg = own(INTERRUPT_MSG, e.cause)?.(C, e) ?? null;
  if (msg) C.bad(`H5.${e.cause}`, msg, e.pos);
  noteCause(C, e);
  noteInterrupted(C, e);
};

// Closing latches at rootExit or at the first violation (Terms).
const latch = (h) => {
  if (h.latched) return;
  h.latched = true;
  if (h.t?.work) h.t = { ...h.t, latchIn: true };
};

const onViolation = (C, e) => {
  const { h, bad } = C;
  if (e.kind === 'foreign') bad('H1.foreign', M.foreign, e.pos);
  const before = h.latched;
  if (!h.latched && !h.rootExited) h.violFirst = true;
  h.anyViol = true;
  latch(h);
  const t = h.t;
  const placed = t?.work && (t.cause === 'local' || (before && t.latchIn));
  if (e.kind === 'refusedAtClosing' && !placed) {
    bad('H6.refused', M.refused, e.pos);
  }
};

const onFreeze = (C) => {
  const { h } = C;
  h.frozen = true;
  if (h.t) h.t = { ...h.t, frozen: true };
  if (h.t?.need || h.needOrphan) h.needFrozen = true;
};

const onRootExit = (C) => {
  latch(C.h);
  C.h.rootExited = true;
};

const STEPS = { turn: onTurn, consume: onConsume, sample: onSample,
  deliver: onDeliver, release: onRelease, interrupt: onInterrupt,
  violation: onViolation, freeze: onFreeze, rootExit: onRootExit };

// Terms, "Ends": whether an issue is a real mismatch, a command index
// within journalIn that holds a different command.
const realMismatch = (a, e) => {
  const there = a.hjinList.find((x) => x.idx === e.cmdIdx);
  return e.cmdIdx < a.hjinList.length && there?.e === 'cmd'
    && !same(there.cmd, e.cmd ?? null);
};

// The stretches of issues that are real mismatches, by position, so that
// the end judges the last issue within the cut (F3): cut bookkeeping,
// kept only when a mismatch occurs.
const noteIssue = (a, e) => {
  const real = realMismatch(a, e);
  const last = a.hreal.at(-1);
  const open = last?.to === null;
  if (real && !open) a.hreal = [...a.hreal, { from: e.pos, to: null }];
  if (!real && open) {
    a.hreal = [...a.hreal.slice(0, -1), { ...last, to: e.pos }];
  }
};

// The step's context: the state's copy, and the frame's records.
const context = (a, e, P, off) => ({ h: { ...a.h }, P, e, jin: a.hjin,
  jinList: a.hjinList, bad: failer(a, off), cond: condFailer(a, off),
  early: earlyFailer(a, off),
  resolveEarly: (op, pos) => resolveEarly(a, op, pos),
  delivered: (idx, pos, op) => noteDelivery(a, idx, pos, op),
  missed: holdMiss(a, off), issued: dropMiss(a),
  consumed: (idx, pos) => { a.hcons = { ...a.hcons, [idx]: pos }; } });

// One event: the step works on a shallow copy of the state and replaces
// whatever it changes, so the state it was given is never changed.
const event = (off) => (a, e, P) => {
  const C = context(a, e, P, off);
  checkPlace(C, e);
  const id = checkIdOwed(C, e);
  if (e.t === 'issue') onIssue(C, id.met);
  if (e.t === 'issue') noteIssue(a, e);
  // After the issue's own checks, as H3.extra comes before H3.id in H.
  settleId(C, id);
  own(STEPS, e.t)?.(C, e);
  checkExits(C, e);
  a.h = C.h;
};

/**
 * The H monitor's claim for monitors.mjs's frame, H0 first (R30), with the
 * rules named in `off` removed (gate integrity). The frame's records
 * beside the state (failures held, the first delivery and consume of each
 * entry, the mismatch stretches) carry positions: cut bookkeeping.
 */
export const hClaim = (off = new Set()) => withShape(off, {
  fresh: () => ({ h: freshH(), hjin: {}, hjinList: [], hp: null,
    hearly: null, hdel: {}, hdelOp: {}, hcons: {}, hreal: [], hcond: [],
    hdl: {} }),
  start: startH,
  event: event(off),
  end: endH(off),
});
