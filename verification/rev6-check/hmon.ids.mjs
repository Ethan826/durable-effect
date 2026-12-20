// The H monitor's ids and what they owe (HISTORY.md, "What the executor
// owes", and Terms, "Recorded"). Only the journal's first id notification
// of a call or send owes anything or records its id, whether or not that
// notification was consumed (F2). The journal reaches the monitor only at
// the attempt's end, so where the entries seen so far do not settle
// whether a consumed id is that first one, a failure that turns on it is
// held as a condition on the journal's first id and judged at the end.
// `C` is the step's context, as in hmon.issue.mjs.

import { add, addBy, put, own, has, firstIdIn, holds }
  from './hmon.base.mjs';

const idsOf = (map, of) => own(map, of) ?? [];

/**
 * Whether id entry `k` of command `of` is the journal's first: true or
 * false when journalIn and the ids consumed so far settle it, else null.
 * journalIn is a prefix of the journal, so it holds every entry below k
 * when k lies within it.
 */
export const firstness = (C, of, k) => {
  if (idsOf(C.h.idAll, of).some((x) => x < k)) return false;
  const j = firstIdIn(C.jinList, of);
  if (j !== Infinity) return j === k;
  return k < C.jinList.length ? true : null;
};

// What the first id of a call or send owes when the race consumes it.
const idOwes = (C, idx, entryIdx) => {
  const { h } = C;
  const c = own(h.calls, idx);
  const owner = own(C.P.ops, c.op)?.fiber ?? null;
  if (c.c === 'send' && holds(C, owner, c.op) && !h.latched) {
    return { entryIdx, fiber: owner,
      cmd: { c: 'attach', op: c.op, target: c.key } };
  }
  const owes = h.relSeen.includes(c.op) && !h.completed.includes(idx)
    && !c.comp;
  return owes ? { entryIdx, fiber: null,
    cmd: { c: 'cancelCall', target: idx, by: 'executor' } } : null;
};

// An id consumed outside the freeze that may be its journal's first
// records the id (Terms, "Recorded"), whether or not its call or send was
// issued yet (review mxuuxod1-uk8nkt F2).
const recordId = (C, of, k, first) => {
  const { h } = C;
  h.idLive = put(h.idLive, of, add(idsOf(h.idLive, of), k));
  if (first) h.idFirst = add(h.idFirst, of);
};

// Such an id of a call or send this attempt issued before it also owes.
const liveId = (C, of, k, first) => {
  recordId(C, of, k, first);
  const owed = idOwes(C, of, k);
  C.h.idOwed = owed && { ...owed, of, cond: first === null };
};

/** The race consumed id entry `k` of command `of`. */
export const consumeId = (C, of, k) => {
  const { h } = C;
  const first = firstness(C, of, k);
  h.idAll = put(h.idAll, of, add(idsOf(h.idAll, of), k));
  if (h.frozen || first === false) return;
  if (has(h.calls, of)) liveId(C, of, k, first);
  else recordId(C, of, k, first);
};

/**
 * Whether `of`'s id is recorded now: true, false, or the consumed ids
 * that record it if one of them proves to be the journal's first.
 */
export const recordedNow = (C, of) => {
  if (C.h.idFirst.includes(of)) return true;
  const ks = idsOf(C.h.idLive, of)
    .filter((k) => firstness(C, of, k) === null);
  return ks.length ? ks : false;
};

/** Whether `of`'s id is recorded, once the journal is known. */
export const recordedIn = (h, journal, of) =>
  idsOf(h.idLive, of).includes(firstIdIn(journal, of));

const OP_CMDS = new Set(['run', 'sleep', 'call', 'send', 'attach']);

// Whether journal command `c.of` makes its result a journal turn's cause:
// a command of a program operation, and not a run released before its
// result was consumed (`c.rel`; Terms, "Journal turns").
const causeIn = (journal, P, c) => {
  const cmd = journal.find((x) => x.idx === c.of && x.e === 'cmd')?.cmd;
  return !!cmd && OP_CMDS.has(cmd.c) && has(P.ops, cmd.op)
    && !(cmd.c === 'run' && c.rel.includes(cmd.op));
};

/**
 * Whether a held condition holds in the journal: on a first id, or (kind
 * "cause") that a journal turn's entry is no cause.
 */
export const condHolds = (journal, P) => (c) => (c.kind === 'cause'
  ? !causeIn(journal, P, c)
  : c.ks.includes(firstIdIn(journal, c.of)) === (c.when === 'in'));

// The call or send that `op` names, if this attempt issued one.
const callOf = (h, op) => Object.keys(h.calls).map(Number)
  .find((i) => h.calls[i].op === op);

/**
 * H3: the first release of a call or send whose id is recorded owes the
 * executor's cancel in the same turn's work; `ks` names the ids that
 * must prove first when that is not yet settled.
 */
export const releaseOwes = (C, e) => {
  const { h } = C;
  if (h.relSeen.includes(e.op)) return;
  h.relSeen = add(h.relSeen, e.op);
  const idx = callOf(h, e.op);
  if (idx === undefined) return;
  h.relCalls = add(h.relCalls, idx);
  const rec = recordedNow(C, idx);
  const owes = rec !== false && !h.completed.includes(idx)
    && !h.calls[idx].comp && h.t?.work;
  const ob = { target: idx, turn: h.t?.ref ?? null,
    ks: rec === true ? null : rec };
  if (owes) h.relOwed = addBy(h.relOwed, ob, 'target');
};
