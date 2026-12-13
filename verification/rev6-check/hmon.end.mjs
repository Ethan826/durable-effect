// The H monitor's checks at an attempt's end (hmon.mjs): what the open
// turn and the attempt still owe, what an output end needs, the journal's
// entries against the consumes and deliveries made from them, and the
// failures held during the attempt, judged against the cut (coordinator
// ruling 9). journalOut reaches the monitor only here: a consume whose
// entry differs from it (F1) is found here, and so is the journal's first
// id of each command, on which held conditions turn (F2).

import { same, isId, isOff, stopsAt, own, M, RULE_ORDER }
  from './hmon.base.mjs';
import { closeWork } from './hmon.events.mjs';
import { recordedIn, condHolds } from './hmon.ids.mjs';

const sendResult = (journal) => {
  const sends = new Set(journal.filter((x) => x.e === 'cmd'
    && x.cmd.c === 'send').map((x) => x.idx));
  return journal.some((x) => x.e === 'notif' && sends.has(x.of)
    && !isId(x.value));
};

// Terms, "Ends": the last issue within the cut is a real mismatch (F3).
const mismatchReal = (a) => a.hreal.some((r) => r.from <= a.cut
  && (r.to === null || r.to > a.cut));

// An id's command still owed at the end; one whose id was not yet settled
// as its journal's first is owed only if it is (F2).
const idStillOwed = (C) => {
  const ob = C.h.idOwed;
  return !!ob && (!ob.cond || condHolds(C.journal)({ of: ob.of,
    ks: [ob.entryIdx], when: 'in' }));
};

// The end's checks of the open turn and of what the attempt owes.
const endOwed = (C, a, stops) => {
  const { h, bad } = C;
  if (!stops && a.pos - 1 > a.cut) bad('H1.afterEnd', M.afterEnd);
  if (!stops && idStillOwed(C)) bad('H3.id', M.missing);
  const waiting = h.t?.need || h.needOrphan;
  if (waiting && !stops && !h.needFrozen) bad('H1.sample', M.firstIssue);
  closeWork(C, null, stops);
};

const entryForm = (x) => ({ e: x?.e ?? null, of: x?.of ?? null,
  v: x?.value ?? null });

// F1: each consume within the cut carried the entry journalOut holds at
// its index (its kind, the command it answers and its value).
const forgedConsume = (C, a) => Object.entries(a.hcons)
  .filter(([, pos]) => pos <= a.cut).some(([idx]) => {
    const j = C.journal.find((x) => x.idx === Number(idx));
    const c = own(C.h.consumed, idx);
    return !same(entryForm(j), { e: c.e, of: c.of, v: c.v });
  });

// H6, F4: each delivery carried entry N as the journal holds it, as well
// as the race consumed it (compared when the delivery was made).
const opIn = (C, idx) => own(C.h.cmds, idx)?.op ?? own(C.jin, idx)?.op
  ?? C.journal.find((x) => x.idx === idx)?.cmd?.op;
const journalAgrees = (C) => (idx) => {
  const j = C.journal.find((x) => x.idx === idx);
  const c = own(C.h.consumed, idx);
  return j?.e === 'notif' && !isId(j.value) && same(j.value, c?.v)
    && opIn(C, j.of) === opIn(C, c?.of);
};

// The entries delivered within the cut: the predicate reads the trace
// only up to end.at, so a delivery after it is not judged (R1).
const withinCut = (a) => Object.entries(a.hdel)
  .filter(([, pos]) => pos <= a.cut).map(([idx]) => Number(idx));

// Closing's local turn: an output end has it, and so does an attempt that
// latched closing and did not stop (F8; a suspended end is no stop).
const localOwed = (C, item) => {
  const { h, bad } = C;
  if (h.localSeen) return;
  if (item.end.kind === 'output') bad('H1.local', M.noLocal);
  else if (h.latched && !stopsAt(item.end) && !h.frozen) {
    bad('H1.local', M.unclosed);
  }
};

// H1 at the end: closing's local turn, and a mismatch that is real.
const endShape = (C, a, item) => {
  localOwed(C, item);
  if (item.end.detail === 'mismatch' && !mismatchReal(a)) {
    C.bad('H1.mismatch', M.mismatch);
  }
};

// The output rule (H3): each released call or non-compensation send that
// has not completed has its id recorded and its cancel issued.
const uncancelled = (C) => C.h.relCalls.some((i) => !C.h.calls[i].comp
  && !C.h.completed.includes(i)
  && !(recordedIn(C.h, C.journal, i) && C.h.cancelled.includes(i)));

// H4: at an output end with no violation, no root or non-daemon fiber
// still holds an operation.
const stillHeld = (C) => Object.keys(C.h.ops).some((op) =>
  own(C.h.ops, op) === 'h'
  && !own(C.P.daemon, own(C.P.ops, op)?.fiber));

// The end's checks of an output end and of the journal.
const endOutput = (C, a, item) => {
  const { h, bad } = C;
  const output = item.end.kind === 'output';
  if (output && uncancelled(C)) bad('H3.output', M.output);
  if (sendResult(C.journal)) bad('H3.sendResult', M.sendResult);
  if (output && !h.anyViol && stillHeld(C)) bad('H4.output', M.held);
  if (!withinCut(a).every(journalAgrees(C))) {
    bad('H6.deliver', M.deliverEntry);
  }
};

// The earliest use of an op before its issue, if within the cut: H7 if
// the op's first issue also came within the cut, else the holder rule
// (F5). Either may be removed (null).
const earlyFailure = (a) => {
  const e = a.hearly;
  if (!e || e.pos > a.cut) return null;
  const h7 = e.issuedAt !== null && e.issuedAt <= a.cut;
  const f = h7 ? e.alt : e.f;
  return f && { pos: e.pos, rule: h7 ? 'H7' : e.rule, f };
};

// The held conditions on first ids that hold, within the cut (F2).
const condFailure = (a, journal) => a.hcond.filter((c) => c.pos <= a.cut)
  .filter(condHolds(journal)).map((c) => ({ pos: c.pos, rule: c.rule,
    f: { msg: c.msg, detail: { pos: c.pos } } }))[0] ?? null;

// The earliest failure held during the attempt that lies within the cut.
const heldFailure = (a, journal) => {
  const normal = a.hp && a.hp.pos <= a.cut ? a.hp : null;
  return [normal, earlyFailure(a), condFailure(a, journal)]
    .filter(Boolean).sort((x, y) => x.pos - y.pos)[0] ?? null;
};

const rank = (rule) => RULE_ORDER.indexOf(rule);

/** The H monitor's attempt start: the journal it replays. */
export const startH = (a, item) => {
  a.hjinList = item.journalIn;
  a.hjin = Object.fromEntries(item.journalIn.filter((x) => x.e === 'cmd')
    .map((x) => [x.idx, { c: x.cmd.c, op: x.cmd.op ?? null,
      key: x.cmd.key ?? null }]));
};

// The failures the end itself finds, in H's order.
const endFound = (off, a, item, C0) => {
  const found = [];
  const bad = (rule, msg) => {
    if (!isOff(off, rule)) found.push({ rule, msg });
  };
  const cond = (rule, msg, pos, c) => {
    if (condHolds(C0.journal)(c)) bad(rule, msg);
  };
  const C = { ...C0, bad, cond };
  endOwed(C, a, stopsAt(item.end));
  endShape(C, a, item);
  endOutput(C, a, item);
  return found.sort((x, y) => rank(x.rule) - rank(y.rule))[0] ?? null;
};

/**
 * The H monitor's verdict at an attempt's end, `off` rules removed. A
 * consume whose entry differs from the journal is reported before a held
 * failure of a later rule, as H reports rules in order: the monitor read
 * the forged entry online, and what it held after it may be its echo.
 */
export const endH = (off) => (a, item, P) => {
  const C = { h: { ...a.h }, P, jin: a.hjin, journal: item.journalOut };
  const forged = !isOff(off, 'H1.consume') && forgedConsume(C, a);
  const held = heldFailure(a, item.journalOut);
  if (forged && !(held && rank(held.rule) < rank('H1.consume'))) {
    return { msg: M.consume, detail: {} };
  }
  if (held) return held.f;
  const first = endFound(off, a, item, C);
  return first ? { msg: first.msg, detail: {} } : null;
};
