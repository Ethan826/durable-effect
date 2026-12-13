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

// H's messages; each names the invariant it breaks (H1 to H7).
const M_H1 = {
  noTurn: 'H1: event has no turn field',
  foreign: 'H1: a violation of kind foreign',
  afterEnd: 'H1: event after an output or suspended end',
  consume: 'H1: consumed entry differs from the journal',
  place: 'H1: event outside the work of the turn it names',
  handler: "H1: handler event outside every turn's work",
  firstIssue: "H1: a turn's first issue is not its own sample",
  owner: 'H1: sample applied for a turn that did not issue it',
  deadlinePlace: 'H1: deadline sleep is not the next issue after its run',
  linkPlace:
    "H1: next link outside the turn of the previous link's completion",
  cause: 'H1: journal turn caused by an entry that is no cause',
  latch: 'H1: turn taken after closing latched',
  local: "H1: local turn other than closing's one",
  noLocal: "H1: output without closing's local turn",
  unclosed: 'H1: closing latched without its local turn',
  mismatch: 'H1: end marked mismatch matches the journal',
};
const M_H23 = {
  noCause: 'H2: issue has no cause',
  by: 'H2: cause does not fit the command',
  sample: 'H2: sample issue is not a sample for no fiber',
  stmt: 'H2: command matches no statement of its fiber',
  twice: 'H2: statement issued twice',
  link: 'H2: link does not continue its sleep',
  linkTwice: 'H2: two next links for one completion',
  linkMissing: 'H2: next link not issued',
  deadline: 'H2: deadline sleep does not fit its run',
  deadlineMissing: 'H2: run issued without its deadline sleep',
  missing: 'H3: owed command not issued',
  unowed: 'H3: command issued that nothing owes',
  output: 'H3: output with a released call not cancelled',
  sendResult: 'H3: result notification of a send',
};
const M_H45 = {
  early: 'H7: operation used before its first issue',
  holder: 'H4: release of an operation the fiber does not hold',
  race: "H4: race release without the race's winner",
  interrupt: 'H4: interrupt release the fiber could not make',
  exit: 'H4: event of a fiber after its exit release',
  sameTurn: 'H4: interrupted fiber kept an operation past the turn',
  held: 'H4: output with an operation still held',
  timeout: 'H5: timeout interrupt',
  cancel: "H5: cancel interrupt not of the root in K1's work",
  cancelTwice: 'H5: two cancel interrupts',
  cancelAfterExit: 'H5: cancel interrupt after an exit interrupt',
  exitFiber: 'H5: exit interrupt of the root or a daemon',
  exitTwice: 'H5: two exit interrupts of a fiber',
  rootAfterExit: 'H5: root event after an exit interrupt',
  closing: 'H5: closing interrupt closing may not make',
  closingTwice: 'H5: fiber interrupted twice at closing',
  closingMissing:
    'H5: fiber holding an operation not interrupted at closing',
  raceWon: 'H5: race interrupt without a race won',
  racePair: 'H5: race interrupts and releases do not pair',
};
const M_H6 = {
  latched: 'H6: delivery or start after closing latched',
  deliverTurn: 'H6: delivery outside a journal turn',
  deliverEntry: "H6: delivery does not match its turn's entry",
  deliverHolder: 'H6: delivery to a fiber that does not hold the operation',
  deliverTwice: 'H6: two deliveries in one turn',
  deliverLink: 'H6: delivery of a sleep link before the last',
  deliverMissing: 'H6: journal turn did not deliver its entry',
  refused: 'H6: refused start outside closing',
  dropped: 'H6: journal turn for a result its holder had released',
};

/** H's messages; each names the invariant it breaks (H1 to H7). */
export const M = { ...M_H1, ...M_H23, ...M_H45, ...M_H6 };

/**
 * H's rules in the order H reports them, so that failures the end finds
 * together are reported as H reports them.
 */
export const RULE_ORDER = ['fields', 'H2.by', 'H1.foreign', 'H1.afterEnd',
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
  if (!a.hp || pos < a.hp.pos) a.hp = { pos, rule, f: failure(msg, pos) };
};

/**
 * Records a failure at `pos` that holds only if the journal's first id
 * of command `cond.of` is among `cond.ks` (`cond.when` "in") or is not
 * ("out"); the end judges it once journalOut is known (F2).
 */
export const condFailer = (a, off) => (rule, msg, pos, cond) => {
  if (isOff(off, rule)) return;
  a.hcond = [...a.hcond, { rule, msg, pos, of: cond.of, ks: cond.ks,
    when: cond.when }];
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
 * the cut): only its first use is recorded.
 */
export const useEarly = (C, e, rule, msg) => {
  const { h } = C;
  if (has(h.ops, e.op) || has(h.early, e.op)) return;
  h.early = put(h.early, e.op, 'open');
  C.early(e.op, rule, msg, e.pos);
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
export const noteDelivery = (a, idx, pos) => {
  if (!has(a.hdel, idx)) a.hdel = { ...a.hdel, [idx]: pos };
};

/** The state of one attempt, before its first event. */
export const freshH = () => ({
  t: null, needOrphan: false, needFrozen: false, latched: false,
  violFirst: false, rootExited: false, anyViol: false, localSeen: false,
  frozen: false, k1: null, k1Started: false, cancelSeen: false,
  ops: {}, early: {}, stmt: [], sleepSum: {}, lastSleep: {},
  linkEarly: [], linkPrevs: [], runs: {}, dlDone: [], dlOwed: [],
  prevIssue: null, cmds: {}, consumed: {}, calls: {}, attachOf: {},
  idAll: {}, idLive: {}, idFirst: [], completed: [], relSeen: [],
  relCalls: [], cancelled: [], idOwed: null, relOwed: [], keep: [],
  raceOpen: [], closingOwed: [], closingInts: [], exitInts: [],
  exitRel: [], interrupted: [], deliveredTo: [],
});
