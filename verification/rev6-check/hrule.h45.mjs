// H4, releases, and H5, interrupt causes (HISTORY.md, "Why each event
// happened"). Each rule compares a release's or an interrupt's cause with
// the owner (from issue), earlier deliver and interrupt events, the
// program's race, uninterruptible and ensuring statements and daemon
// flags, K1, rootExit, closing's turn and the end kind.

import { fail, earliest, workAt, stopsIn, holds, heldBy, interruptedBefore,
  localTurn } from './hrule.index.mjs';

const INTERRUPTS = new Set(['cancel', 'exit', 'closing']);
const FIBER_EVENTS = new Set(['deliver', 'interrupt', 'release', 'issue',
  'clock', 'draw']);

const of = (I, t) => I.ev.filter((e) => e.t === t);
const fiberOf = (I, id) => I.P.fibers.get(id);
const issuedLater = (I, op, pos) => (I.times.get(op)?.anyIssue ?? -1) > pos;
const delivered = (I, fiber, op, pos) => of(I, 'deliver').some((e) =>
  e.fiber === fiber && e.op === op && e.pos < pos);

// ------------------------------------------------------------------ H4

/**
 * A release names an operation the fiber holds: it owns it and has not
 * had it delivered or released. One named before its first issue is H7's.
 */
export const holder = (I) => earliest(of(I, 'release').map((e) =>
  (holds(I, e.fiber, e.op, e.pos) || issuedLater(I, e.op, e.pos) ? null
    : fail('H4: release of an operation the fiber does not hold', e.pos))));

// The other operation of a race of `fiber` that names `op`.
const partners = (I, fiber, op) => (fiberOf(I, fiber)?.races ?? [])
  .filter((ops) => ops.includes(op))
  .map((ops) => ops.find((x) => x !== op));

/** Cause race: the race's other operation was delivered first. */
export const race = (I) => earliest(of(I, 'release')
  .filter((e) => e.cause === 'race').map((e) =>
    (partners(I, e.fiber, e.op).some((o) => delivered(I, e.fiber, o, e.pos))
      ? null : fail("H4: race release without the race's winner", e.pos))));

/**
 * Cause interrupt: the fiber was interrupted, and it awaits or races the
 * operation outside every region and finalizer.
 */
export const interrupt = (I) => earliest(of(I, 'release')
  .filter((e) => e.cause === 'interrupt').map((e) =>
    (interruptedBefore(I, e.fiber, e.pos)
      && fiberOf(I, e.fiber)?.free.has(e.op) ? null
      : fail('H4: interrupt release the fiber could not make', e.pos))));

const afterExit = (I, r) => I.ev.find((e) => e.pos > r.pos
  && FIBER_EVENTS.has(e.t) && e.fiber === r.fiber
  && !(e.t === 'release' && e.cause === 'exit'));

/** Cause exit: the fiber shows no later event but other exit releases. */
export const exit = (I) => earliest(of(I, 'release')
  .filter((e) => e.cause === 'exit').map((r) => {
    const later = afterExit(I, r);
    return later
      ? fail('H4: event of a fiber after its exit release', later.pos) : null;
  }));

// What an interruption owes is a release with cause interrupt or exit (F2
// of gate review mxmez3pn-u0kuph): a race release does not answer it.
const ANSWERS = new Set(['interrupt', 'exit']);

const releasedIn = (I, fiber, op, from, until) => of(I, 'release')
  .some((e) => e.fiber === fiber && e.op === op && ANSWERS.has(e.cause)
    && e.pos > from && e.pos < until);

// An interrupted fiber with no region releases all it holds in that work.
const keptPast = (I, x) => {
  const w = workAt(I, x.pos);
  if (!w || fiberOf(I, x.fiber)?.region !== false) return null;
  const kept = heldBy(I, x.fiber, x.pos)
    .filter((op) => !releasedIn(I, x.fiber, op, x.pos, w.end));
  return kept.length && !stopsIn(I, x.pos, w.end)
    ? fail('H4: interrupted fiber kept an operation past the turn', w.end,
      { kept }) : null;
};

/** The same-turn release rule. */
export const sameTurn = (I) => earliest(of(I, 'interrupt')
  .filter((x) => INTERRUPTS.has(x.cause)).map((x) => keptPast(I, x)));

/** At an output end with no violation, no root or non-daemon holds. */
export const output = (I) => {
  if (I.att.end.kind !== 'output' || I.violation !== Infinity) return null;
  const end = I.ev.length;
  const live = [...I.P.fibers.values()].filter((f) => !f.daemon)
    .flatMap((f) => heldBy(I, f.id, end));
  return live.length
    ? fail('H4: output with an operation still held', end, { live }) : null;
};

// ------------------------------------------------------------------ H5

/** `timeout`: no statement of the grammar produces it. */
export const timeout = (I) => earliest(of(I, 'interrupt')
  .filter((x) => x.cause === 'timeout')
  .map((x) => fail('H5: timeout interrupt', x.pos)));

const exits = (I) => of(I, 'interrupt').filter((x) => x.cause === 'exit');

// One cancel interrupt: the root, in K1's work, before any exit interrupt.
const cancelFailure = (I, x, k) => {
  const w = workAt(I, x.pos);
  if (x.fiber !== I.P.root || !w || w !== I.k1) {
    return "H5: cancel interrupt not of the root in K1's work";
  }
  if (k > 0) return 'H5: two cancel interrupts';
  return exits(I).some((y) => y.pos < x.pos)
    ? 'H5: cancel interrupt after an exit interrupt' : null;
};

/** `cancel`. */
export const cancel = (I) => earliest(of(I, 'interrupt')
  .filter((x) => x.cause === 'cancel').map((x, k) => {
    const msg = cancelFailure(I, x, k);
    return msg ? fail(msg, x.pos) : null;
  }));

const rootAfter = (I, x) => I.ev.find((e) => e.pos > x.pos
  && e.fiber === I.P.root && !(e.t === 'release' && e.cause === 'exit'));

const exitFailure = (I, x, k, all) => {
  const f = fiberOf(I, x.fiber);
  if (x.fiber === I.P.root || !f || f.daemon) {
    return fail('H5: exit interrupt of the root or a daemon', x.pos);
  }
  if (all.slice(0, k).some((y) => y.fiber === x.fiber)) {
    return fail('H5: two exit interrupts of a fiber', x.pos);
  }
  const later = rootAfter(I, x);
  return later ? fail('H5: root event after an exit interrupt', later.pos)
    : null;
};

/** `exit`: a non-root, non-daemon fiber, once; the root's body ended. */
export const exitCause = (I) => earliest(exits(I)
  .map((x, k, all) => exitFailure(I, x, k, all)));

// Whether `f` had its exit interrupt before `pos`: its body has ended.
const exitedBefore = (I, f, pos) =>
  exits(I).some((y) => y.fiber === f && y.pos < pos);

// Closing interrupts a fiber that has not ended: a daemon, or any fiber
// when a violation latched closing.
const mayClose = (I, x) => {
  const f = fiberOf(I, x.fiber);
  const ended = exitedBefore(I, x.fiber, x.pos);
  return !!f && !ended && (f.daemon || I.violation < I.rootExit);
};

const closings = (I) => of(I, 'interrupt').filter((x) => x.cause === 'closing');

const closingFailure = (I, x, k, all) => {
  if (workAt(I, x.pos)?.cause !== 'local' || !mayClose(I, x)) {
    return fail('H5: closing interrupt closing may not make', x.pos);
  }
  return all.slice(0, k).some((y) => y.fiber === x.fiber)
    ? fail('H5: fiber interrupted twice at closing', x.pos) : null;
};

// Every fiber holding an operation at closing's turn event is interrupted,
// unless it already had its exit interrupt (R21: such a fiber is not
// interrupted again at closing).
const unclosed = (I, L) => [...I.P.fibers.keys()]
  .filter((f) => heldBy(I, f, L.pos).length && !exitedBefore(I, f, L.pos))
  .filter((f) => !closings(I).some((x) => x.fiber === f
    && x.pos > L.pos && x.pos < (L.end ?? L.next)));

/** `closing`. */
export const closing = (I) => {
  const L = localTurn(I);
  const missing = L && !stopsIn(I, L.pos, L.end ?? L.next)
    ? unclosed(I, L) : [];
  return earliest([...closings(I).map((x, k, all) =>
    closingFailure(I, x, k, all)),
  missing.length ? fail(
    'H5: fiber holding an operation not interrupted at closing',
    L.end ?? L.next, { missing }) : null]);
};

const wonRace = (I, x) => (fiberOf(I, x.fiber)?.races ?? []).some((ops) =>
  ops.some((op) => delivered(I, x.fiber, op, x.pos)));

// A release paired with interrupt `x` names the loser of one of the
// fiber's races whose other operation was delivered before `x` (F3 of
// gate review mxmez3pn-u0kuph).
const loserAt = (I, x, r) => partners(I, r.fiber, r.op)
  .some((o) => delivered(I, r.fiber, o, x.pos));

const PAIR_MSG = 'H5: race interrupts and releases do not pair';
const LOSER_MSG =
  'H5: race release names no loser of a race won before its interrupt';

// Within one turn's work, a fiber's race interrupts and race releases
// alternate, starting with an interrupt, each followed by one release of
// a race that interrupt settles.
const pairing = (I, w, fiber) => {
  const seq = I.ev.filter((e) => e.pos >= w.start && e.pos < w.end
    && e.fiber === fiber && e.cause === 'race'
    && (e.t === 'interrupt' || e.t === 'release'));
  const bad = seq.find((e, k) => e.t !== (k % 2 ? 'release' : 'interrupt'));
  if (bad) return fail(PAIR_MSG, bad.pos);
  const stray = seq.find((e, k) => k % 2 && !loserAt(I, seq[k - 1], e));
  if (stray) return fail(LOSER_MSG, stray.pos);
  return seq.length % 2 && !stopsIn(I, seq.at(-1).pos, w.end)
    ? fail(PAIR_MSG, w.end) : null;
};

/** `race`. */
export const raceCause = (I) => earliest([
  ...of(I, 'interrupt').filter((x) => x.cause === 'race').map((x) =>
    (wonRace(I, x) ? null
      : fail('H5: race interrupt without a race won', x.pos))),
  ...I.turns.filter((w) => w.start !== null).flatMap((w) =>
    [...I.P.fibers.keys()].map((f) => pairing(I, w, f)))]);
