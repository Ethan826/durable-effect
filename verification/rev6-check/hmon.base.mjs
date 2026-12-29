// Shared pieces of the H monitor (hmon.mjs): its state, kept as plain JSON
// that a step replaces and never changes in place, its messages, and the
// way it records a failure. Written from HISTORY.md, independently of the
// H predicate (hrule*.mjs): it imports nothing from it.
//
// The state holds journal indices, operation names and fiber ids, never
// trace positions or event counters; lists are kept sorted (approved
// design §4.3). A failure found at an event is held, as the other monitors
// hold theirs, at that event's position (the frame's `pend`), and counts
// if the attempt's cut (end.at) reaches it (coordinator ruling 9). Tables
// keyed by an operation name are read through `own`, so that a name an
// object inherits (`constructor`) is not taken for an entry (F5).

import { M } from './hmon.msg.mjs';

/** Whether a value is an invocation id. */
export const isId = (v) =>
  !!v && typeof v === 'object' && 'invocationId' in v;

/** Whether `obj` has its own entry `k` (not one it inherits). */
export const has = (obj, k) => Object.hasOwn(obj, k);

/** The entry `k` of `obj` if it is its own, else undefined. */
export const own = (obj, k) => (Object.hasOwn(obj, k) ? obj[k] : undefined);

const sortKeys = (v) => {
  if (Array.isArray(v)) return v.map(sortKeys);
  if (!v || typeof v !== 'object') return v;
  const keys = Object.keys(v).sort();
  return Object.fromEntries(keys.map((k) => [k, sortKeys(v[k])]));
};

/** Structural equality of two JSON values. */
export const same = (a, b) =>
  JSON.stringify(sortKeys(a)) === JSON.stringify(sortKeys(b));

const byValue = (x, y) => (x < y ? -1 : Number(x > y));

/** A list with `v` added, in sorted order. */
export const add = (list, v) =>
  (list.includes(v) ? list : [...list, v].sort(byValue));

/** A list with `item` added, kept sorted by `item[key]` (F10). */
export const addBy = (list, item, key) =>
  [...list, item].sort((x, y) => byValue(x[key], y[key]));

/** A list without `v`. */
export const drop = (list, v) => list.filter((x) => x !== v);

/** An object with its own key `k` set to `v`. */
export const put = (obj, k, v) => ({ ...obj, [k]: v });

/** Whether the attempt stops at its end (HISTORY.md, Terms, "Stops"). */
export const stopsAt = (end) => !['output', 'suspended'].includes(end.kind)
  || end.detail === 'mismatch';

/** Whether a command is a turn's clock sample. */
export const isSample = (cmd) => cmd?.c === 'run' && cmd.op === 'sample';

/** The key under which a fiber's hold on an operation is kept. */
export const holdKey = (fiber, op) => `${fiber}|${op}`;

/** The command at journal index `idx`: issued here, else in journalIn. */
export const cmdAt = (C, idx) => own(C.h.cmds, idx) ?? own(C.jin, idx)
  ?? null;

/** Whether `fiber` holds `op` now (Terms, "Owner"). */
export const holds = (C, fiber, op) => own(C.h.ops, op) === 'h'
  && own(C.P.ops, op)?.fiber === fiber;

/** The operations `fiber` holds now, sorted. */
export const heldBy = (C, fiber) =>
  Object.keys(C.h.ops).filter((op) => holds(C, fiber, op)).sort();

/** The first id entry of command `of` in `entries`, else Infinity. */
export const firstIdIn = (entries, of) => entries
  .filter((x) => x.e === 'notif' && x.of === of && isId(x.value))
  .reduce((m, x) => Math.min(m, x.idx), Infinity);

/** H's messages (hmon.msg.mjs). */
export { M };

/**
 * H's rules in the order H reports them, so that failures the end finds
 * together are reported as H reports them.
 */
export const RULE_ORDER = ['H2.by', 'H1.foreign', 'H1.afterEnd',
  'H1.consume', 'H1.sampleOwner', 'H1.sample', 'H1.place', 'H1.deadline',
  'H1.link', 'H1.cause', 'H1.latch', 'H1.local', 'H1.mismatch', 'H2.sample',
  'H2.stmt', 'H2.link', 'H2.deadline', 'H3.extra', 'H3.id', 'H3.release',
  'H3.output', 'H3.sendResult', 'H7', 'H4.holder', 'H4.race',
  'H4.interrupt', 'H4.exit', 'H4.sameTurn', 'H4.output', 'H5.timeout',
  'H5.cancel', 'H5.exit', 'H5.closing', 'H5.race', 'H6.latch',
  'H6.deliver', 'H6.link', 'H6.dropped', 'H6.owed', 'H6.refused'];

/** Whether rule `rule` is removed: `off` names it or its invariant. */
export const isOff = (off, rule) =>
  off.has(rule) || off.has(rule.split('.')[0]);

const failure = (msg, pos) => ({ msg, detail: { pos } });

/**
 * Records a failure of rule `rule` at position `pos`, unless the rule is
 * removed, keeping the earliest. H holds its failures itself (`a.hp`) and
 * judges them against the cut at the attempt's end, as the frame judges
 * `pend` (coordinator ruling 9).
 */
export const failer = (a, off) => (rule, msg, pos) => {
  if (isOff(off, rule)) return;
  const tie = a.hp && pos === a.hp.pos && rank(rule) < rank(a.hp.rule);
  if (!a.hp || pos < a.hp.pos || tie) {
    a.hp = { pos, rule, f: failure(msg, pos) };
  }
};

/** A rule's place in H's order, which breaks ties of position. */
export const rank = (rule) => RULE_ORDER.indexOf(rule);

/**
 * The earliest of failures { pos, rule, f }, ties going to the rule H
 * lists first, or null (de-21 ruling 4).
 */
export const earliestRanked = (found) => found.filter(Boolean)
  .sort((x, y) => x.pos - y.pos || rank(x.rule) - rank(y.rule))[0] ?? null;

/**
 * Records a failure at `pos` that holds only if the journal's first id
 * of command `cond.of` is among `cond.ks` (`cond.when` "in") or is not
 * ("out"); the end judges it once journalOut is known (F2).
 */
export const condFailer = (a, off) => (rule, msg, pos, cond) => {
  if (isOff(off, rule)) return;
  a.hcond = [...a.hcond, { rule, msg, pos, ...cond }];
};

/**
 * Records the use of `op` before any issue of it (a release or delivery
 * at `pos`). Its failure depends on whether the op's first issue comes
 * within the cut (H7) or not (`rule`, `msg`: H4's holder rule, or H6's),
 * which only the attempt's end shows (F5): both are kept, and the issue's
 * position once it comes. Only the earliest such use is kept.
 */
export const earlyFailer = (a, off) => (op, rule, msg, pos) => {
  if (a.hearly && a.hearly.pos <= pos) return;
  const f = isOff(off, rule) ? null : failure(msg, pos);
  const alt = isOff(off, 'H7') ? null : failure(M.early, pos);
  if (f || alt) a.hearly = { pos, op, f, alt, rule, issuedAt: null };
};

/**
 * A release or delivery of an operation not issued yet (H7, or H4's
 * holder rule or H6's, `rule` and `msg`, if it is never issued within
 * the cut): only its first use is recorded. Any earlier issue of the
 * name counts, a sample's or a deadline sleep's included (`h.named`), as
 * H's other half counts it (review mxv0g2vn-axsiar, R17).
 */
export const useEarly = (C, e, rule, msg) => {
  const { h } = C;
  if (h.named.includes(e.op) || has(h.early, e.op)) return;
  h.early = put(h.early, e.op, 'open');
  C.early(e.op, rule, msg, e.pos);
};

/**
 * Holds a command H2 owes, missed where its work closed at `pos`, until
 * it is issued (cut bookkeeping beside the state): a run's deadline sleep
 * (key "dl:<run>") or a sleep's next link (key "ln:<prev>"). Issued later,
 * it is H1's misplacement and not H2's missing command (de-21).
 */
export const holdMiss = (a, off) => (key, pos) => {
  const rule = key.startsWith('dl:') ? 'H2.deadline' : 'H2.link';
  if (!isOff(off, rule) && !has(a.hdl, key)) {
    a.hdl = { ...a.hdl, [key]: pos };
  }
};

/** Drops the miss held under `key`, whose command came. */
export const dropMiss = (a) => (key) => {
  const other = ([k]) => k !== key;
  a.hdl = Object.fromEntries(Object.entries(a.hdl).filter(other));
};

/** Notes the first issue of `op` at `pos`, if its use came earlier. */
export const resolveEarly = (a, op, pos) => {
  if (a.hearly?.op !== op || a.hearly.issuedAt !== null) return;
  a.hearly = { ...a.hearly, issuedAt: pos };
};

/**
 * Notes a delivery from journal entry `idx` at `pos`, keeping the first.
 * The end compares only deliveries within the cut with the journal, so
 * the position is cut bookkeeping (rulings 9 and R23(b)); keys are entry
 * indices, which JSON keeps in ascending order.
 */
export const noteDelivery = (a, idx, pos, op) => {
  if (has(a.hdel, idx)) return;
  a.hdel = { ...a.hdel, [idx]: pos };
  // The op delivered for a command not seen online, for the end to
  // compare with journalOut's command (de-21).
  if (op !== undefined) a.hdelOp = { ...a.hdelOp, [idx]: op };
};

/** The state of one attempt, before its first event. */
export const freshH = () => ({
  t: null, needOrphan: false, needFrozen: false, latched: false,
  violFirst: false, rootExited: false, anyViol: false, localSeen: false,
  frozen: false, k1: null, k1Started: false, cancelSeen: false,
  ops: {}, early: {}, stmt: [], sleepSum: {}, lastSleep: {},
  linkEarly: [], linkPrevs: [], runs: {}, dlDone: [], dlOwed: [],
  prevIssue: null, cmds: {}, consumed: {}, calls: {}, attachOf: {},
  idAll: {}, idLive: {}, idFirst: [], completed: [], resultsOf: [],
  relSeen: [], named: [],
  relCalls: [], cancelled: [], idOwed: null, relOwed: [], keep: [],
  raceOpen: [], raceLosers: {}, closingOwed: [], closingInts: [],
  exitInts: [],
  exitRel: [], interrupted: [], deliveredTo: [],
});
