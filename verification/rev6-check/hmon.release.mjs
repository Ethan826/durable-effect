// The H monitor's step for a `release` event: H4's holder and cause
// rules, H5's pairing of race interrupts with race releases, and the
// cancel a release owes (H3, hmon.ids.mjs). `C` is the step's context, as
// in hmon.issue.mjs.

import { add, drop, put, own, has, holdKey, holds, useEarly, M }
  from './hmon.base.mjs';
import { releaseOwes } from './hmon.ids.mjs';

// Whether `fiber` was delivered the other op of a race naming `op`.
const wonRace = (C, fiber, op) => (own(C.P.fib, fiber)?.races ?? [])
  .filter((r) => r.includes(op)).some((r) => r.some((o) => o !== op
    && C.h.deliveredTo.includes(holdKey(fiber, o))));

// H4's interrupt rule: the fiber was interrupted, and awaits the op
// outside every region and finalizer.
const interruptOk = (C, e) => C.h.interrupted.includes(e.fiber)
  && (own(C.P.fib, e.fiber)?.free ?? []).includes(e.op);

// H4's holder and cause rules for a release. A name issued before, even
// one that is no operation (a sample's), is judged here; one not issued
// yet is H7's or the holder rule's at the end (useEarly).
const issuedName = (h, op) => has(h.ops, op) || h.named.includes(op);
const releaseCause = (C, e) => {
  const { h, bad } = C;
  if (issuedName(h, e.op) && !holds(C, e.fiber, e.op)) {
    bad('H4.holder', M.holder, e.pos);
  }
  if (e.cause === 'race' && !wonRace(C, e.fiber, e.op)) {
    bad('H4.race', M.race, e.pos);
  }
  if (e.cause === 'interrupt' && !interruptOk(C, e)) {
    bad('H4.interrupt', M.interrupt, e.pos);
  }
};

// H5's race pairing: a race release follows its fiber's race interrupt,
// and names a loser of a race won when that interrupt came (F3 of gate
// review mxmez3pn-u0kuph).
const racePairing = (C, e) => {
  const { h } = C;
  if (e.cause !== 'race' || !h.t?.work) return;
  const open = h.raceOpen.includes(e.fiber);
  if (!open) C.bad('H5.race', M.racePair, e.pos);
  else if (!(own(h.raceLosers, e.fiber) ?? []).includes(e.op)) {
    C.bad('H5.race', M.raceLoser, e.pos);
  }
  h.raceOpen = drop(h.raceOpen, e.fiber);
};

// An interruption is answered only by a release with cause interrupt or
// exit (F2 of gate review mxmez3pn-u0kuph).
const ANSWERS = new Set(['interrupt', 'exit']);

/** A release event (H4, H5, H3). */
export const onRelease = (C, e) => {
  const { h } = C;
  releaseCause(C, e);
  racePairing(C, e);
  releaseOwes(C, e);
  useEarly(C, e, 'H4.holder', M.holder);
  if (own(h.ops, e.op) !== 'd') h.ops = put(h.ops, e.op, 'r');
  if (ANSWERS.has(e.cause)) h.keep = drop(h.keep, holdKey(e.fiber, e.op));
  if (e.cause === 'exit') h.exitRel = add(h.exitRel, e.fiber);
};
