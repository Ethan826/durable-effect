// The H monitor's step for an `issue` event: H1's placement of samples,
// fiber issues, deadline sleeps and links; H2's fit with the program; and
// H3's matching of attaches and the executor's cancels with what is owed.
// `C` is the step's context: { h (the state, replaced field by field), P
// (the program index), bad (records a failure), cond (records one that
// turns on the journal's first id), e (the event) }.

import { same, add, drop, put, own, has, isSample, M }
  from './hmon.base.mjs';

const MAX_LINK = 2;
const HOLDABLE = new Set(['run', 'sleep', 'call', 'send']);
const isDeadline = (cmd) => cmd?.c === 'sleep' && cmd.op === 'deadline';

// The causes a command can have (H2).
const causesFor = (h, cmd) => {
  if (isSample(cmd)) return ['sample'];
  if (isDeadline(cmd)) return ['deadline'];
  if (cmd?.c === 'attach') return ['id'];
  if (cmd?.c === 'cancelCall') return ['id', 'release'];
  const later = cmd?.c === 'sleep' && has(h.sleepSum, cmd.op);
  return later ? ['link'] : ['fiber'];
};

// A sample out of place: an earlier turn never issued its own, this turn
// issues something else first, or no turn is waiting for one.
const misplaced = (h, waiting, mine, cmd) => h.needOrphan
  || (waiting && !mine) || (!waiting && isSample(cmd));

// H1: a first or journal turn's first issue is its own sample; no other
// issue is a sample.
const firstIssue = (C) => {
  const { h, e } = C;
  const waiting = h.t?.need;
  const mine = waiting && isSample(e.cmd)
    && same(e.cause, { by: 'sample', turn: h.t.ref });
  if (misplaced(h, waiting, mine, e.cmd)) {
    C.bad('H1.sample', M.firstIssue, e.pos);
  }
  h.needOrphan = false;
  if (waiting) h.t = { ...h.t, need: false, sIdx: mine ? e.cmdIdx : null };
};

// H2: a fiber's issue matches a statement of its body, once; the first
// link of a long sleep is 2 ms.
const fits = (st, cmd) => {
  if (st.s === 'run') return cmd.c === 'run';
  if (st.s !== 'sleep') return cmd.c === 'call' || cmd.c === 'send';
  return cmd.c === 'sleep' && cmd.ms === Math.min(st.ms, MAX_LINK);
};

const byFiber = (C) => {
  const { h, e, P, bad } = C;
  const op = e.cmd?.op;
  const st = own(P.ops, op);
  if (!st || st.fiber !== e.fiber || !fits(st, e.cmd)) {
    bad('H2.stmt', M.stmt, e.pos);
  } else if (h.stmt.includes(op)) {
    bad('H2.stmt', M.twice, e.pos);
  }
  if (op !== undefined) h.stmt = add(h.stmt, op);
  if (h.latched) bad('H6.latch', M.latched, e.pos);
};

// H1: the deadline sleep is the next issue after its run's, in the same
// turn's work, for the run's fiber.
const deadlinePlaced = (C, run) => {
  const prev = C.h.prevIssue;
  return !!prev && prev.idx === run && prev.inWork && !!C.h.t?.work
    && prev.fiber === C.e.fiber;
};

// H2: it is as long as the run's deadline, and the run's only one.
const fitsRun = (C, run) => has(C.h.runs, run) && isDeadline(C.e.cmd)
  && C.e.cmd.ms === own(C.h.runs, run) && !C.h.dlDone.includes(run);

const byDeadline = (C) => {
  const { h, e } = C;
  const run = e.cause.run;
  if (!deadlinePlaced(C, run)) C.bad('H1.deadline', M.deadlinePlace, e.pos);
  if (!fitsRun(C, run)) C.bad('H2.deadline', M.deadline, e.pos);
  h.dlDone = add(h.dlDone, run);
  h.dlOwed = drop(h.dlOwed, run);
  C.issued(`dl:${run}`);
};

// The next link continues the sleep: after its latest link, for the same
// fiber, with the rest of its ms, at most 2.
const continues = (C) => {
  const { h, e, P } = C;
  const op = e.cmd?.op;
  const last = own(h.lastSleep, op);
  const rest = (own(P.ops, op)?.ms ?? 0) - (own(h.sleepSum, op) ?? 0);
  const ms = Math.min(MAX_LINK, rest);
  return !!last && last.idx === e.cause.prev && last.fiber === e.fiber
    && ms > 0 && e.cmd.ms === ms;
};

// H1 and H2 for a link: in the turn of its predecessor's completion; one
// per completion; continuing the sleep.
const byLink = (C) => {
  const { h, e, bad } = C;
  const prev = e.cause.prev;
  const t = h.t;
  if (!(t?.work && t.cause === 'journal' && t.entryOf === prev)) {
    bad('H1.link', M.linkPlace, e.pos);
  }
  if (h.linkPrevs.includes(prev)) bad('H2.link', M.linkTwice, e.pos);
  else if (!continues(C)) bad('H2.link', M.link, e.pos);
  h.linkPrevs = add(h.linkPrevs, prev);
  if (t?.linkPrev === prev) h.t = { ...t, linkPrev: null };
  C.issued(`ln:${prev}`);
};

const isOwedKind = (e) => e.cmd?.c === 'attach'
  || (e.cmd?.c === 'cancelCall' && e.cmd.by === 'executor')
  || ['id', 'release'].includes(e.cause?.by);

// The release obligation an executor cancel meets, if any.
const releaseMet = (h, e) => e.cause?.by === 'release' && h.t?.work
  && e.fiber === null && h.relOwed.find((o) => o.target === e.cmd?.target
    && same(o.turn, e.cause.turn)
    && same(e.cmd, { c: 'cancelCall', target: o.target, by: 'executor' }));

// H3: an attach or an executor cancel meets an open obligation, else
// nothing owes it. One that rests on an id not yet settled as the
// journal's first is unowed if that id proves not to be (F2).
const owedIssue = (C, matchedId) => {
  const { h, e } = C;
  if (!isOwedKind(e) || matchedId) return;
  const ob = releaseMet(h, e);
  if (!ob) { C.bad('H3.extra', M.unowed, e.pos); return; }
  h.relOwed = h.relOwed.filter((o) => o !== ob);
  if (ob.ks === null) return;
  C.cond('H3.extra', M.unowed, e.pos, { of: ob.target, ks: ob.ks,
    when: 'out' });
};

// A sleep link and its sum; a link before the last is early. Only an
// index's first issue names its command there (mxv3tajo-lzwp5b F1).
const recordSleep = (C, cmd, first) => {
  const { h, e, P } = C;
  const sum = (own(h.sleepSum, cmd.op) ?? 0) + cmd.ms;
  h.sleepSum = put(h.sleepSum, cmd.op, sum);
  h.lastSleep = put(h.lastSleep, cmd.op, { idx: e.cmdIdx, fiber: e.fiber });
  if (first && sum < (own(P.ops, cmd.op)?.ms ?? 0)) {
    h.linkEarly = add(h.linkEarly, e.cmdIdx);
  }
};

// A run whose statement declares a deadline owes its deadline sleep, which
// fits the first command issued at the run's index (F5, `record`).
const recordRun = (C, cmd, first) => {
  const { h, e } = C;
  const deadline = own(C.P.ops, cmd.op)?.deadline;
  if (deadline === undefined) return;
  if (first) h.runs = put(h.runs, e.cmdIdx, deadline);
  h.dlOwed = add(h.dlOwed, e.cmdIdx);
};

// A call or send, with whether it is a compensation (Terms).
const recordCall = (C, cmd) => {
  const { h, e } = C;
  if (!['call', 'send'].includes(cmd.c) || has(h.calls, e.cmdIdx)) return;
  h.calls = put(h.calls, e.cmdIdx, { op: cmd.op, c: cmd.c,
    key: cmd.key ?? null, comp: cmd.c === 'send' && h.k1Started });
  // A call whose result was consumed before it was issued has completed
  // (Terms, "Completed").
  if (cmd.c === 'call' && h.resultsOf.includes(e.cmdIdx)) {
    h.completed = add(h.completed, e.cmdIdx);
  }
};

// An attach, with its send, which has completed if the attach's result was
// consumed before the attach was issued.
const recordAttach = (C, cmd) => {
  const { h, e } = C;
  const send = Object.keys(h.calls).find((i) => h.calls[i].key === cmd.target);
  if (send === undefined) return;
  h.attachOf = put(h.attachOf, e.cmdIdx, +send);
  if (h.resultsOf.includes(e.cmdIdx)) h.completed = add(h.completed, +send);
};

// An attach; an executor cancel; and the ops now held.
const recordOthers = (C, cmd) => {
  const { h, P } = C;
  if (cmd.c === 'attach') recordAttach(C, cmd);
  if (cmd.c === 'cancelCall' && cmd.by === 'executor') {
    h.cancelled = add(h.cancelled, cmd.target);
  }
  // Only an operation is held: a sample or a deadline sleep is none.
  if (HOLDABLE.has(cmd.c) && has(P.ops, cmd.op) && !has(h.ops, cmd.op)) {
    h.ops = put(h.ops, cmd.op, 'h');
  }
};

// H7: the op was used before this, its first issue; whether that counts
// depends on the cut, so the use's failure resolves at the end (F5).
const resolveUse = (C, op) => {
  const { h } = C;
  if (op === undefined || own(h.early, op) !== 'open') return;
  C.resolveEarly(op, C.e.pos);
  h.early = put(h.early, op, 'resolved');
};

// An index's command is its first issue's, as H's other half reads it.
const record = (C) => {
  const { h, e } = C;
  const cmd = e.cmd;
  const first = !has(h.cmds, e.cmdIdx);
  if (first) {
    h.cmds = put(h.cmds, e.cmdIdx, { c: cmd.c, op: cmd.op ?? null,
      key: cmd.key ?? null });
  }
  if (cmd.op !== undefined) h.named = add(h.named, cmd.op);
  if (cmd.c === 'sleep' && !isDeadline(cmd)) recordSleep(C, cmd, first);
  if (cmd.c === 'run') recordRun(C, cmd, first);
  recordCall(C, cmd);
  recordOthers(C, cmd);
  resolveUse(C, cmd.op);
};

const BY = { fiber: byFiber, deadline: byDeadline, link: byLink };

// H2: the cause fits the command, a sample is for no fiber; H1: an issue
// by a fiber or a release lies in the work of the turn it names.
const issueShape = (C, by) => {
  const { h, e, bad } = C;
  if (!causesFor(h, e.cmd).includes(by)) bad('H2.by', M.by, e.pos);
  firstIssue(C);
  if (by === 'sample' && !(isSample(e.cmd) && e.fiber === null)) {
    bad('H2.sample', M.sample, e.pos);
  }
  const named = by === 'fiber' || by === 'release';
  if (named && !(h.t?.work && same(h.t.ref, e.cause.turn))) {
    bad('H1.place', M.place, e.pos);
  }
};

/** The H monitor's step for an issue. */
export const onIssue = (C, matchedId) => {
  const { h, e } = C;
  const by = e.cause?.by;
  issueShape(C, by);
  own(BY, by)?.(C);
  owedIssue(C, matchedId);
  record(C);
  h.prevIssue = { idx: e.cmdIdx, fiber: e.fiber ?? null,
    inWork: !!h.t?.work };
};
