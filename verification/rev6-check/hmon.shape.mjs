// The H monitor's H0, shape (owner ruling R30): the history decodes
// against HISTORY.md's format. Checked first, around the rest of the H
// monitor (hmon.mjs): the program at each attempt's start, each event
// before H's other rules see it, and the end's kind. Written from
// HISTORY.md independently of the predicate's H0 (hrule.h0.mjs).
//
// The first event that fails H0 is kept with its position, cut
// bookkeeping (ruling 9, R23(b)), and no later event reaches H's other
// rules: if the cut lies at or after it, H0 is the verdict; if before,
// every later event lies after the cut, where H judges nothing.

import { isOff } from './hmon.base.mjs';

const listed = (...xs) => new Set(xs);
const EVENT_TYPES = listed('issue', 'sdkIssue', 'consume', 'sample',
  'deliver', 'interrupt', 'abort', 'clock', 'draw', 'violation', 'freeze',
  'warn', 'rootExit', 'turn', 'release', 'wrapper', 'enter', 'refuse',
  'done', 'settle', 'propose');
// Per event type, the causes the format lists.
const CAUSES = {
  interrupt: listed('cancel', 'race', 'timeout', 'closing', 'exit'),
  release: listed('interrupt', 'race', 'exit'),
  turn: listed('journal', 'local', 'first'),
};
const BY = listed('fiber', 'deadline', 'sample', 'release', 'id', 'link');
const END_KINDS = listed('output', 'suspended', 'ended', 'crashed',
  'killed', 'retry');
const WITH_FIBER = listed('issue', 'deliver', 'interrupt', 'release',
  'clock', 'draw');
const NAME = /^[a-z][a-z0-9]*$/;

const SHAPE_MSG = {
  name: 'H0: program operation name outside the format',
  fiber: 'H0: event names a fiber the program does not declare',
  event: 'H0: event type outside the format',
  issue: 'H0: issue cause outside the format',
  interrupt: 'H0: interrupt cause outside the format',
  release: 'H0: release cause outside the format',
  turn: 'H0: turn cause outside the format',
  end: 'H0: end kind outside the format',
};

const declared = (P, fiber) => typeof fiber === 'string'
  && Object.hasOwn(P.daemon, fiber);

// The program text's names (the frame's index lists them).
const programMsg = (P) => {
  if (!P.names.every((n) => typeof n === 'string' && NAME.test(n))) {
    return SHAPE_MSG.name;
  }
  return P.forks.every((f) => declared(P, f)) ? null : SHAPE_MSG.fiber;
};

// An issue's cause kind, left to the fields rule when it has none.
const byMsg = (e) => (e.cause?.by === undefined || BY.has(e.cause.by)
  ? null : SHAPE_MSG.issue);

const causeMsg = (e) => {
  if (e.t === 'issue') return byMsg(e);
  const causes = Object.hasOwn(CAUSES, e.t) ? CAUSES[e.t] : null;
  return !causes || causes.has(e.cause) ? null : SHAPE_MSG[e.t];
};

const fiberMsg = (P, e) => {
  if (!WITH_FIBER.has(e.t) || declared(P, e.fiber)) return null;
  return e.t === 'issue' && e.fiber === null ? null : SHAPE_MSG.fiber;
};

const eventMsg = (P, e) => (EVENT_TYPES.has(e.t)
  ? causeMsg(e) ?? fiberMsg(P, e) : SHAPE_MSG.event);

const endMsg = (end) => (END_KINDS.has(end.kind)
  && [undefined, 'mismatch'].includes(end.detail) ? null : SHAPE_MSG.end);

/**
 * The H monitor's claim `claim` with H0 checked first, unless `off`
 * removes it (gate integrity).
 */
export const withShape = (off, claim) => {
  if (isOff(off, 'H0')) return claim;
  return {
    ...claim,
    fresh: (item) => ({ ...claim.fresh(item), h0: null }),
    start: (a, item, P, x) => {
      claim.start(a, item, P, x);
      const msg = programMsg(P);
      if (msg) a.h0 = { pos: -1, msg };
    },
    event: (a, e, P, x) => {
      if (a.h0) return;
      const msg = eventMsg(P, e);
      if (msg) a.h0 = { pos: e.pos, msg };
      else claim.event(a, e, P, x);
    },
    end: (a, item, P, x) => {
      if (a.h0 && a.h0.pos <= a.cut) {
        return { msg: a.h0.msg, detail: { pos: a.h0.pos } };
      }
      const msg = endMsg(item.end);
      return msg ? { msg, detail: {} } : claim.end(a, item, P, x);
    },
  };
};
