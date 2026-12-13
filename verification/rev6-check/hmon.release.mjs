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

// H4's holder and cause rules for a release.
const releaseCause = (C, e) => {
  const { h, bad } = C;
  if (has(h.ops, e.op) && !holds(C, e.fiber, e.op)) {
    bad('H4.holder', M.holder, e.pos);
  }
  if (e.cause === 'race' && !wonRace(C, e.fiber, e.op)) {
    bad('H4.race', M.race, e.pos);
  }
  if (e.cause === 'interrupt' && !interruptOk(C, e)) {
    bad('H4.interrupt', M.interrupt, e.pos);
  }
};

// H5's race pairing: a race release follows its fiber's race interrupt.
const racePairing = (C, e) => {
  const { h } = C;
  if (e.cause !== 'race' || !h.t?.work) return;
  if (!h.raceOpen.includes(e.fiber)) C.bad('H5.race', M.racePair, e.pos);
  h.raceOpen = drop(h.raceOpen, e.fiber);
};

/** A release event (H4, H5, H3). */
export const onRelease = (C, e) => {
  const { h } = C;
  releaseCause(C, e);
  racePairing(C, e);
  releaseOwes(C, e);
  useEarly(C, e, 'H4.holder', M.holder);
  if (own(h.ops, e.op) !== 'd') h.ops = put(h.ops, e.op, 'r');
  h.keep = drop(h.keep, holdKey(e.fiber, e.op));
  if (e.cause === 'exit') h.exitRel = add(h.exitRel, e.fiber);
};
