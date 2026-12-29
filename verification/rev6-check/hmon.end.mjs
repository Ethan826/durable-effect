// The H monitor's checks at an attempt's end (hmon.mjs): what the open
// turn and the attempt still owe, what an output end needs, the journal's
// entries against the consumes and deliveries made from them, and the
// failures held during the attempt, judged against the cut (coordinator
// ruling 9). journalOut reaches the monitor only here: a consume whose
// entry differs from it (F1) is found here, and so is the journal's first
// id of each command, on which held conditions turn (F2).

import { same, isId, isOff, stopsAt, own, has, M, earliestRanked }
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
  return !!ob && (!ob.cond || condHolds(C.journal, C.P)({ of: ob.of,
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

// The earliest position, within the cut, among `table`'s entries (index
// to position) that `bad` picks, as a failure of `rule`, else null.
const firstBad = (a, table, bad, rule, msg) => {
  const pos = Object.entries(table).filter(([, p]) => p <= a.cut)
    .filter(([idx]) => bad(Number(idx))).map(([, p]) => p)
    .reduce((m, p) => Math.min(m, p), Infinity);
  return pos === Infinity ? null : { pos, rule, f: failure(msg, pos) };
};

const failure = (msg, pos) => ({ msg, detail: { pos } });

// F1: each consume within the cut carried the entry journalOut holds at
// its index (its kind, the command it answers and its value).
const forgedAt = (C, a) => (idx) => {
  const j = C.journal.find((x) => x.idx === idx);
  const c = own(C.h.consumed, idx);
  return !same(entryForm(j), { e: c.e, of: c.of, v: c.v });
};

// H6, F4: each delivery carried entry N as the journal holds it, as well
// as the race consumed it (compared when the delivery was made).
const opIn = (C, idx) => own(C.h.cmds, idx)?.op ?? own(C.jin, idx)?.op
  ?? C.journal.find((x) => x.idx === idx)?.cmd?.op;
// A delivered op kept for a command not seen online names that command's
// op in journalOut.
const opAgrees = (C, a, j) => !has(a.hdelOp, j.idx)
  || opIn(C, j.of) === own(a.hdelOp, j.idx);

const journalAgrees = (C, a) => (idx) => {
  const j = C.journal.find((x) => x.idx === idx);
  const c = own(C.h.consumed, idx);
  return j?.e === 'notif' && !isId(j.value) && same(j.value, c?.v)
    && opIn(C, j.of) === opIn(C, c?.of) && opAgrees(C, a, j);
};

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

// The held conditions that hold, within the cut (F2, and a journal turn's
// cause on a command not seen online).
const condFailures = (a, journal, P) => a.hcond
  .filter((c) => c.pos <= a.cut).filter(condHolds(journal, P))
  .map((c) => ({ pos: c.pos, rule: c.rule, f: failure(c.msg, c.pos) }));

// The deadline sleeps and next links missed where their work closed, and
// never issued after.
const missFailure = ([key, pos]) => (key.startsWith('dl:')
  ? { pos, rule: 'H2.deadline', f: failure(M.deadlineMissing, pos) }
  : { pos, rule: 'H2.link', f: failure(M.linkMissing, pos) });
const deadlineFailures = (a) => Object.entries(a.hdl)
  .filter(([, pos]) => pos <= a.cut).map(missFailure);

// The failures held during the attempt that lie within the cut.
const heldFailures = (a, journal, P) => [a.hp && a.hp.pos <= a.cut ? a.hp
  : null, earlyFailure(a), ...condFailures(a, journal, P),
...deadlineFailures(a)];

// The failures the journal shows at the consumes and deliveries made
// within the cut: a consume whose entry differs from journalOut's (F1), a
// delivery whose entry differs from it (H6, F4; R1: only within the cut).
const journalFailures = (C, a, off) => [
  isOff(off, 'H1.consume') ? null
    : firstBad(a, a.hcons, forgedAt(C, a), 'H1.consume', M.consume),
  isOff(off, 'H6.deliver') ? null : firstBad(a, a.hdel,
    (idx) => !journalAgrees(C, a)(idx), 'H6.deliver', M.deliverEntry)];

/** The H monitor's attempt start: the journal it replays. */
export const startH = (a, item) => {
  a.hjinList = item.journalIn;
  a.hjin = Object.fromEntries(item.journalIn.filter((x) => x.e === 'cmd')
    .map((x) => [x.idx, { c: x.cmd.c, op: x.cmd.op ?? null,
      key: x.cmd.key ?? null }]));
};

// The end's own records of failures, each at the attempt's end: the
// position after the last event within the cut, where H's predicate
// places what is still owed there.
const endRecorder = (off, a, C0, found) => {
  const end = a.cut + 1;
  const bad = (rule, msg) => {
    if (!isOff(off, rule)) found.push({ rule, pos: end, f: failure(msg, end) });
  };
  const cond = (rule, msg, pos, c) => {
    if (condHolds(C0.journal, C0.P)(c)) bad(rule, msg);
  };
  const missed = (key) => (key.startsWith('dl:')
    ? bad('H2.deadline', M.deadlineMissing) : bad('H2.link', M.linkMissing));
  return { ...C0, bad, cond, missed };
};

// The failures the end itself finds.
const endFound = (off, a, item, C0) => {
  const found = [];
  const C = endRecorder(off, a, C0, found);
  endOwed(C, a, stopsAt(item.end));
  endShape(C, a, item);
  endOutput(C, a, item);
  return found;
};

/**
 * The H monitor's verdict at an attempt's end, `off` rules removed: the
 * earliest failure, held during the attempt or found now, ties going to
 * the rule H lists first, as H's predicate reports (de-21 ruling 4). A
 * consume whose entry differs from the journal comes before anything the
 * monitor held after it from the entry it carried.
 */
export const endH = (off) => (a, item, P) => {
  const C = { h: { ...a.h }, P, jin: a.hjin, journal: item.journalOut };
  return earliestRanked([...heldFailures(a, item.journalOut, P),
    ...journalFailures(C, a, off), ...endFound(off, a, item, C)])?.f
    ?? null;
};
