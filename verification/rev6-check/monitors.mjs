// Online monitors, one per predicate in predicates.mjs (same ids). Each is
// { id, init(), step(M, item), verdict(M) } over the event stream of
// HISTORY.md's last section, with M plain JSON; step never mutates its M.
//
// These are written from the statements, independently of predicates.mjs:
// they import nothing from it. The predicates are the reference; the test
// (monitors.test.mjs) checks that each monitor's verdict is null exactly
// when its predicate's is, on every hand-built history.
//
// State discipline. A monitor keeps no event list. Per attempt it keeps a
// small base (event count, the positions of the root's exit, the first
// violation and the freeze, the commands issued so far as { c, op, fiber },
// and the open turn) and what its own claim needs, listed at each monitor.
// Positions are kept only where the claim depends on the attempt's cut
// (end.at), which the stream reveals only at attemptEnd: such a failure is
// held as "pending at position p" and confirmed if p <= end.at. Across
// attempts a monitor keeps only its claim's summary.

import { hClaim } from './hmon.mjs';
import { own, firstIdIn } from './hmon.base.mjs';

const ABORTED = 'aborted';
const isId = (v) => !!v && typeof v === 'object' && 'invocationId' in v;
const same = (a, b) => JSON.stringify(sortKeys(a)) === JSON.stringify(sortKeys(b));
const sortKeys = (v) => {
  if (Array.isArray(v)) return v.map(sortKeys);
  if (v && typeof v === 'object') {
    return Object.fromEntries(Object.keys(v).sort().map((k) => [k, sortKeys(v[k])]));
  }
  return v;
};
const fail = (msg, detail = {}) => ({ msg, detail: JSON.parse(JSON.stringify(detail)) });
// Drops keys whose value is undefined, so state stays plain JSON.
const def = (o) => Object.fromEntries(Object.entries(o).filter(([, v]) => v !== undefined));
const isSampleOp = (op) => typeof op === 'string' && op.startsWith('sample:');
const byValue = (x, y) => (x < y ? -1 : Number(x > y));
// Adds a value to a list kept in canonical (sorted) order, as a new list.
const addTo = (list, v) =>
  (list.includes(v) ? list : [...list, v].sort(byValue));

// Tables keyed by an operation name stay plain objects (ruling 6): they are
// read only through own-property lookups, so a name an object inherits
// (`constructor`) is never taken for an entry, and written as own keys, so
// `__proto__` is an entry and not the object's prototype.
const has = (table, k) => Object.hasOwn(table, k);
const setAt = (table, k, v) => Object.defineProperty(table, k,
  { value: v, writable: true, enumerable: true, configurable: true });
// Sets entry `k` only if the table has none.
const setFirst = (table, k, v) => {
  if (!has(table, k)) setAt(table, k, v);
};

// ------------------------------------------------------------ program

// { root, daemon: { fiber: bool },
//   ops: { op: { fiber, s, ms, deadline, prot } },
//   fib: { fiber: { region, races: [[a, b]], free: [op] } } }
// `free` lists the ops of awaits and races outside every region and
// finalizer; `region` says whether the body has one at all (H4). The
// tables are built with Object.fromEntries, so any name, `__proto__`
// included, becomes an own entry (review F3). Each statement is visited
// as [statement, prot], prot saying whether a region or finalizer is
// around it.

const STARTS = new Set(['run', 'sleep', 'call']);
const REGIONS = new Set(['uninterruptible', 'ensuring']);

// An operation's entry: its fiber and kind, and a sleep's ms or a run's
// deadline where the statement has one.
const opEntry = (fiber, st, prot) => [st.op,
  def({ fiber, s: st.s, prot, ms: st.ms, deadline: st.deadline })];

// The operations an await or a race names, if no region is around it.
const freeOps = (st, prot) => {
  if (prot) return [];
  if (st.s === 'await') return [st.op];
  return st.s === 'race' ? st.ops : [];
};

// The statements a region holds: an uninterruptible body and an ensuring
// finalizer are protected; an ensuring body keeps what is around it.
const guarded = (x) => [x, true];
const regionStmts = (st, prot) => {
  const keeps = (x) => [x, prot];
  if (st.s === 'uninterruptible') return st.body.map(guarded);
  return st.s === 'ensuring'
    ? [...st.body.map(keeps), ...st.finalizer.map(guarded)] : [];
};

// Records one statement of `fiber`, then the statements it holds.
const visitStmt = (out, fiber) => ([st, prot]) => {
  const f = out.fib[fiber];
  if (STARTS.has(st.s)) out.ops.push(opEntry(fiber, st, prot));
  f.free.push(...freeOps(st, prot));
  if (st.s === 'race') f.races.push(st.ops);
  if (REGIONS.has(st.s)) f.region = true;
  regionStmts(st, prot).forEach(visitStmt(out, fiber));
};

const emptyFiber = (f) => [f.id, { region: false, races: [], free: [] }];
const unguarded = (st) => [st, false];
const daemonFlag = (f) => [f.id, !!f.daemon];

const indexProgram = (program) => {
  const out = { ops: [],
    fib: Object.fromEntries(program.fibers.map(emptyFiber)) };
  const visitFiber = (f) => f.body.map(unguarded)
    .forEach(visitStmt(out, f.id));
  program.fibers.forEach(visitFiber);
  return { root: program.fibers[0]?.id ?? 'f0',
    daemon: Object.fromEntries(program.fibers.map(daemonFlag)),
    ops: Object.fromEntries(out.ops), fib: out.fib };
};

// --------------------------------------------------------- the frame

// The base every monitor keeps for the open attempt.
const baseAttempt = (item) => ({
  n: item.n, pos: 0, rootExit: null, viol: null, freeze: null,
  cmd: {}, jin: Object.fromEntries(item.journalIn.filter((e) => e.e === 'cmd')
    .map((e) => [e.idx, def({ c: e.cmd.c, op: e.cmd.op })])),
  seg: null, nSeg: 0, pend: null, hit: null,
});

const closing = (a) => Math.min(a.rootExit ?? Infinity, a.viol ?? Infinity);
// A failure that holds if `pos` is within the cut; an infinite position
// can never be within it.
const pend = (a, pos, f) => {
  if (Number.isFinite(pos) && (!a.pend || pos < a.pend.pos)) a.pend = { pos, f };
};
const hit = (a, f) => { if (!a.hit) a.hit = f; };

const cmdOf = (a, idx) => a.cmd[idx] ?? a.jin[idx] ?? null;
const classify = (a, entry) => {
  if (!entry) return { k: 'missing' };
  if (entry.e === 'cancel') return { k: 'cancel' };
  if (entry.e !== 'notif') return { k: entry.e };
  const cmd = cmdOf(a, entry.of);
  if (!cmd) return { k: 'orphan' };
  if (isId(entry.value)) return { k: 'id', c: cmd.c, op: cmd.op };
  if (cmd.c === 'run' && cmd.op === 'sample') return { k: 'sample' };
  if (cmd.c === 'sleep' && cmd.op === 'deadline') return { k: 'deadline' };
  return { k: 'result', c: cmd.c, op: cmd.op };
};

const trackBase = (a, e) => {
  if (e.t === 'rootExit' && a.rootExit === null) a.rootExit = e.pos;
  if (e.t === 'violation' && a.viol === null) a.viol = e.pos;
  if (e.t === 'freeze' && a.freeze === null) a.freeze = e.pos;
  if (e.t === 'issue' && !(e.cmdIdx in a.cmd) && e.cmd) {
    a.cmd[e.cmdIdx] = def({ c: e.cmd.c, op: e.cmd.op, fiber: e.fiber });
  }
};

const journalCmd = (journal, idx) => {
  const e = journal.find((x) => x.idx === idx);
  return e?.e === 'cmd' ? e.cmd : null;
};
const runResult = (journal, op) => {
  const runs = new Set(journal.filter((e) => e.e === 'cmd' && e.cmd.c === 'run'
    && e.cmd.op === op).map((e) => e.idx));
  return journal.find((e) => e.e === 'notif' && runs.has(e.of) && !isId(e.value)) ?? null;
};
const outputIdx = (journal) => journal.find((e) => e.e === 'output')?.idx ?? Infinity;

// Copy-on-write. A step never mutates the state it is given: it shallow-
// copies the state and copies only what the step writes in place.
// - The program index is written once, then shared.
// - The cross-attempt summary x is written only by end hooks and the
//   helpers they call; start, event, turnEnd and final hooks only read it.
// - On a trace event the open attempt is shallow-copied (its scalar fields
//   are then the step's own), and only the fields written in place are
//   copied: the base's commands and open turn when the event writes them,
//   and the fields the claim lists in `mut` for the event's type. Every
//   other field of the attempt is only ever replaced, never written in
//   place, so sharing it is safe. monitors.test.mjs checks on every
//   history that no step changes its input.
// - On a boundary item: attemptStart builds a fresh attempt, and its start
//   hooks only read x; attemptEnd's end and turnEnd hooks only read the
//   attempt in place and replace whole top-level fields of it (S7's
//   turnEnd may set a.hit or a.pend to an object), and the attempt is
//   dropped after them, so a shallow copy suffices.
// - x is copied two levels deep at attemptEnd, because end hooks set its
//   fields or set and append entries of the arrays and maps it holds,
//   and never write deeper. Everywhere else, invocationEnd included, x is
//   shared.
// - Stream values stay faithful. Sharing, and copyTo's spread at its last
//   level, keep own keys such as "__proto__" that JSON.parse can give a
//   delivered value; the old deep copy assigned with out[k] = and dropped
//   them. (copyTo assigns only x's own top-level keys, the claims' names.)
// Copies v to the given depth and shares what lies deeper. Every level is
// built as own keys (de-21: a deeper table may be keyed by `__proto__`).
const copyTo = (v, depth) => {
  if (depth === 0 || v === null || typeof v !== 'object') return v;
  const below = (x) => copyTo(x, depth - 1);
  if (Array.isArray(v)) return depth === 1 ? v.slice() : v.map(below);
  if (depth === 1) return { ...v };
  const entryBelow = ([k, x]) => [k, below(x)];
  return Object.fromEntries(Object.entries(v).map(entryBelow));
};

// A field written in place is listed as "name" (its own entries are set or
// appended, never changed) or "name:d" (parts d - 1 levels below it are
// changed in place): it is copied to that depth.
const parseFields = (fields) => fields.map((f) => {
  const [k, d] = f.split(':');
  return [k, d ? Number(d) : 1];
});

const copyFields = (out, a, fields) => {
  for (const [k, d] of fields) if (k in a) out[k] = copyTo(a[k], d);
  return out;
};

// The base writes its command map only on an issue, and its open turn only
// on a sample, issue, delivery or interruption, or on the event right after
// the turn's first sample. The open turn's arrays are replaced, never
// appended to in place, so a one-level copy of the turn suffices.
const SEG_WRITERS = new Set(['sample', 'issue', 'deliver', 'interrupt']);
const copyBase = (out, a, t) => {
  if (t === 'issue') out.cmd = { ...a.cmd };
  const seg = a.seg;
  if (seg && (SEG_WRITERS.has(t) || (seg.samples.length > 0 && seg.afterSample === null))) {
    out.seg = { ...seg };
  }
};

const stepEvent = (claim, M0, item) => {
  const t = item.event.t;
  const a = { ...M0.a };
  copyBase(a, M0.a, t);
  const mine = claim.mut0[t];
  if (mine) copyFields(a, M0.a, mine);
  const e = { ...item.event, pos: a.pos };
  a.pos += 1;
  if (e.t === 'turn') openTurn(claim, a, e, M0.P, M0.x);
  trackBase(a, e);
  if (a.seg) noteTurn(a.seg, e);
  if (claim.event) claim.event(a, e, M0.P, M0.x);
  const verdict = a.hit && !claim.deferHits ? tag(a.hit, a.n) : null;
  return { ...M0, a, verdict };
};

// The boundary items, each writing only the copy M it is given.
const startStep = (claim, M, item) => {
  M.a = { ...baseAttempt(item), ...(claim.fresh ? claim.fresh(item) : {}) };
  if (claim.start) claim.start(M.a, item, M.P, M.x);
};

// The attempt's verdict: a failure already hit, else one held on the cut
// that lies within it, else the claim's end hook; none if the claim voids
// the attempt.
const attemptVerdict = (claim, M, item) => {
  const a = M.a;
  if (claim.voids && claim.voids(a)) return null;
  const held = a.pend && a.pend.pos <= a.cut ? a.pend.f : null;
  return a.hit ?? held ?? (claim.end ? claim.end(a, item, M.P, M.x) : null);
};

const endStep = (claim, M, item) => {
  const a = M.a;
  a.cut = item.end.at;
  a.endKind = item.end.kind;
  // The last turn ends where the trace ends, as the predicates' last
  // segment does; a cut at or past it leaves that turn complete.
  if (a.seg && claim.turnEnd) claim.turnEnd(a, a.seg, M.P, M.x, a.pos);
  const f = attemptVerdict(claim, M, item);
  if (f) M.verdict = tag(f, a.n);
  M.a = null;
};

// The stream ends here (HISTORY.md, "The event stream"); H0 rejects any
// item after it (review mxv0g2vn-axsiar F2).
const finalStep = (claim, M, item) => {
  M.ended = true;
  if (claim.final) M.verdict = claim.final(M.x, item, M.P) ?? null;
};

const programStep = (claim, M, item) => {
  M.P = indexProgram(item.program);
};

const BOUNDARY = { program: programStep, attemptStart: startStep,
  attemptEnd: endStep, invocationEnd: finalStep };

// Only end hooks write x, at most two levels deep (see above). Sharing x
// (invocationEnd and the rest) and copyTo's spread (attemptEnd) keep own
// keys such as "__proto__", which the old out[k] = copy dropped, so stream
// values stay faithful.
const stepBoundary = (claim, M0, item) => {
  const x = item.s === 'attemptEnd' ? copyTo(M0.x, 2) : M0.x;
  const M = { ...M0, a: M0.a && { ...M0.a }, x, verdict: null };
  own(BOUNDARY, item.s)?.(claim, M, item);
  return M;
};

// Wraps a claim into a monitor. A claim is { x0(), fresh(item),
// start(a, item, P, x), event(a, e, P, x), turnEnd(a, seg, P, x, nextPos),
// end(a, item, P, x), final(x, item, P), decode(M, item),
// afterVerdict(M, item) }. Every hook is optional and may write only to
// the copies of a it is given, and to copies of x in end hooks only, at
// most two levels deep. `end` sees a.cut. `decode` (H0) judges each
// stream item as it was given, before the frame reads any of it, and
// only reads M. A decode failure sets the verdict (review
// mxuuxod1-uk8nkt F4, F5). Once a verdict exists, `afterVerdict` alone
// handles further items and returns the next state. H uses it to keep
// checking shape after a semantic failure, replacing that verdict if
// a later item fails H0. An H0 verdict is final (owner ruling R9).
const parsedMut = ([t, f]) => [t, parseFields(f)];
const monitorStep = (claim) => (M, item) => {
  if (M.verdict) return claim.afterVerdict?.(M, item) ?? M;
  const bad = claim.decode ? claim.decode(M, item) : null;
  if (bad) return { ...M, verdict: bad };
  return item.s === 'event' ? stepEvent(claim, M, item)
    : stepBoundary(claim, M, item);
};
const monitor = (id, claim0) => {
  const mut0 = Object.fromEntries(Object.entries(claim0.mut ?? {})
    .map(parsedMut));
  const claim = { ...claim0, mut0 };
  return {
  id,
  init: () => ({ P: null, a: null, x: claim.x0 ? claim.x0() : {},
    verdict: null, ended: false }),
  step: monitorStep(claim),
  verdict: (M) => M.verdict,
  };
};

const tag = (f, n) => ({ msg: f.msg, detail: { attempt: n, ...f.detail } });

// The open turn's summary: where it started, its cause, its sample, the
// first event after the sample, its deliveries and its issues.
const openTurn = (claim, a, e, P, x) => {
  if (a.seg && claim.turnEnd) claim.turnEnd(a, a.seg, P, x, e.pos);
  a.nSeg += 1;
  a.seg = { start: e.pos, cause: e.cause, entryIdx: e.entryIdx ?? null, k: a.nSeg,
    samples: [], afterSample: null, dels: [], issues: [], acts: [] };
};

// Events that show nothing about a turn's progress: the closure lifecycle
// and warnings (ruling 15).
const NO_PROGRESS = new Set(['wrapper', 'enter', 'refuse', 'done', 'settle',
  'propose', 'warn']);

const noteTurn = (seg, e) => {
  const firstSample = seg.samples[0];
  if (firstSample !== undefined && seg.afterSample === null
    && e.pos > firstSample.pos && !NO_PROGRESS.has(e.t)) {
    seg.afterSample = { pos: e.pos, t: e.t };
  }
  if (e.t === 'sample') seg.samples = [...seg.samples, { pos: e.pos, cmdIdx: e.cmdIdx }];
  if (e.t === 'issue') seg.issues = [...seg.issues, def({ pos: e.pos, idx: e.cmdIdx, c: e.cmd?.c, op: e.cmd?.op })];
  if (e.t === 'deliver') seg.dels = [...seg.dels, { pos: e.pos, op: e.op, value: e.value }];
  if (e.t === 'deliver' || e.t === 'interrupt') seg.acts = [...seg.acts, { pos: e.pos, t: e.t, cause: e.cause ?? null }];
};

// A turn is complete once it ran past its sample inside the attempt: the
// next turn started within the cut, or the first event after its sample
// that shows progress (not a lifecycle event, a warning or a freeze) is
// within the cut. Returns the earliest position whose being within the cut
// makes it complete.
const completeFrom = (seg, nextPos) => {
  const after = seg.afterSample && seg.afterSample.t !== 'freeze'
    ? seg.afterSample.pos : Infinity;
  return Math.min(nextPos, after);
};

// =====================================================================
// S1, S3, S10: comparisons across attempts.
// Kept per attempt: its inputs (consumed entries, in order) and what the
// claim compares of its observable events (issues, deliveries, interrupts,
// clock reads, draws, violations and the root's exit), each tagged with the
// number of inputs seen before it, up to its cut or freeze.
// S1 keeps every observable event and the journaled command of each issue;
// S3 keeps the count of observable events per input count and the
// violations; S10 keeps the draws. The comparison is the predicate's
// "same inputs up to a point" (#37 X1).

const OBSERVABLE = new Set(['issue', 'deliver', 'interrupt', 'clock', 'draw', 'violation', 'rootExit']);

const observedForm = (e) => {
  if (e.t === 'issue') return { t: 'issue', fiber: e.fiber, cmdIdx: e.cmdIdx };
  const { pos, ...rest } = e;
  return rest;
};

const projectionClaim = (keep, compare) => ({
  mut: { consume: ['inputs'],
    ...Object.fromEntries([...OBSERVABLE].map((t) => [t, ['kept']])) },
  x0: () => ({ past: [] }),
  fresh: () => ({ inputs: [], kept: [] }),
  // An input is the consumed entry as journalOut holds it (R15; de-21: the
  // trace's copy may differ), so only its index is kept until the end.
  event: (a, e) => {
    if (e.t === 'consume') a.inputs.push({ pos: e.pos, idx: e.entryIdx });
    if (OBSERVABLE.has(e.t)) {
      const k = keep(e);
      const seen = a.inputs.length;
      if (k !== undefined) a.kept.push({ pos: e.pos, seen, k });
    }
  },
  end: (a, item, P, x) => {
    const mine = projectionOf(a, item.journalOut);
    const f = x.past.map((p) => compare(p, mine)).find(Boolean) ?? null;
    x.past.push(mine);
    return f;
  },
});

// The attempt's projection up to its cut or freeze: its inputs as
// journalOut holds them, what the claim kept, and the journaled command
// of each issue kept.
const projectionOf = (a, journal) => {
  const limit = Math.min(a.cut + 1, a.freeze ?? Infinity);
  const entryOf = (i) => journal.findLast((e) => e.idx === i.idx)
    ?? { missing: i.idx };
  const before = (o) => o.pos < limit;
  const kept = a.kept.filter(before).map((o) => ({ seen: o.seen, k: o.k }));
  const cmds = {};
  const noteCmd = (o) => {
    const c = journalCmd(journal, o.k.cmdIdx);
    if (c) cmds[o.k.cmdIdx] = c;
  };
  kept.filter((o) => o.k?.t === 'issue').forEach(noteCmd);
  return { n: a.n, inputs: a.inputs.filter(before).map(entryOf), kept, cmds };
};

// How far two attempts must agree: k inputs in common; diverged when both
// went on to a different input.
const agreeUpTo = (A, B) => {
  let k = 0;
  while (k < A.inputs.length && k < B.inputs.length && same(A.inputs[k], B.inputs[k])) k += 1;
  return { k, diverged: k < A.inputs.length && k < B.inputs.length };
};

// S1: every observable event, compared in order.
const S1 = projectionClaim((e) => observedForm(e), (A, B) => {
  const { k, diverged } = agreeUpTo(A, B);
  const a = A.kept.filter((o) => o.seen <= k).map((o) => o.k);
  const b = B.kept.filter((o) => o.seen <= k).map((o) => o.k);
  for (let i = 0; i < Math.min(a.length, b.length); i += 1) {
    if (!same(a[i], b[i])) return fail('traces differ before the common cut', { i, a: a[i], b: b[i] });
    if (a[i].t === 'issue') {
      const [ca, cb] = [A.cmds[a[i].cmdIdx], B.cmds[b[i].cmdIdx]];
      if (ca && cb && !same(ca, cb)) return fail('same inputs, different command', { i });
    }
  }
  return diverged && a.length !== b.length ? fail('traces differ before the common cut') : null;
});

// S3: positions of violations among observable events.
const S3 = projectionClaim((e) => (e.t === 'violation' ? { v: e.kind } : null), (A, B) => {
  const { k } = agreeUpTo(A, B);
  const a = A.kept.filter((o) => o.seen <= k);
  const b = B.kept.filter((o) => o.seen <= k);
  const reach = Math.min(a.length, b.length);
  const at = (l) => l.slice(0, reach).map((o, i) => (o.k ? [i, o.k.v] : null)).filter(Boolean);
  return same(at(a), at(b)) ? null : fail('violations at different positions', { a: at(a), b: at(b) });
});

// S10: each fiber's draws.
const S10 = projectionClaim((e) => (e.t === 'draw' ? { f: e.fiber, v: e.value } : undefined), (A, B) => {
  const { k, diverged } = agreeUpTo(A, B);
  const draws = (P) => {
    const m = {};
    P.kept.filter((o) => o.seen <= k && o.k).forEach((o) => { (m[o.k.f] ??= []).push(o.k.v); });
    return m;
  };
  const [da, db] = [draws(A), draws(B)];
  const prefix = (s, l) => s.length <= l.length && s.every((v, i) => same(v, l[i]));
  const bad = [...new Set([...Object.keys(da), ...Object.keys(db)])].find((f) => {
    const [xa, xb] = [da[f] ?? [], db[f] ?? []];
    return diverged ? !same(xa, xb) : !(prefix(xa, xb) || prefix(xb, xa));
  });
  return bad ? fail('draws differ', { fiber: bad }) : null;
});

// =====================================================================
// S2: commands issued in journal order, by their owners, the same on replay.
// Kept for the open attempt: the issues so far (index, fiber, position and
// command) and the sdkIssues so far (index, position and command), each
// command with its keys sorted. Kept across attempts: each attempt's first
// issuer and command per index.

const S2 = {
  mut: { issue: ['iss'], sdkIssue: ['sdk'] },
  x0: () => ({ firsts: [] }),
  fresh: () => ({ iss: [], sdk: [] }),
  event: (a, e) => {
    if (e.t === 'issue') {
      a.iss.push(def({ pos: e.pos, idx: e.cmdIdx, fiber: e.fiber,
        cmd: sortKeys(e.cmd) }));
    }
    if (e.t === 'sdkIssue') {
      a.sdk.push(def({ pos: e.pos, idx: e.cmdIdx, cmd: sortKeys(e.cmd) }));
    }
  },
  end: (a, item, P, x) => {
    const out = item.journalOut;
    if (item.end.detail === 'mismatch') {
      return fail('replay issued a command different from the journal\'s');
    }
    const byIdx = Object.fromEntries(out.map(byIndex));
    const bad = a.iss.find(unowned(P, byIdx));
    const f = prefixOk(a, out) ?? orderOk(a, out, byIdx)
      ?? (bad ? fail('command issued by a fiber that does not own it', bad)
        : null)
      ?? issuerStable(a, x, byIdx) ?? entriesCarried(a, byIdx);
    x.firsts.push(firstIssuers(a, byIdx));
    return f;
  },
  start: (a, item) => { a.journalIn = item.journalIn; },
};

// S2 (issue #48): each issue and sdkIssue within the cut names a cmd entry
// of journalOut and carries its command (HISTORY.md, Journal entries).
// Judged after every older check of S2; the first fault in trace order.
const NO_ENTRY = 'issued command has no cmd entry in the journal';
const OTHER_CMD = 'issued command differs from its journal entry';
const entryFault = (byIdx) => (i) => {
  const c = cmdIn(byIdx, i.idx);
  if (!c) return NO_ENTRY;
  return same(c, i.cmd) ? null : OTHER_CMD;
};
const byPos = (x, y) => x.pos - y.pos;
const entriesCarried = (a, byIdx) => {
  const fault = entryFault(byIdx);
  const inCut = (i) => i.pos <= a.cut;
  const faulty = (i) => fault(i) !== null;
  const bad = [...a.iss, ...a.sdk].filter(inCut).sort(byPos).find(faulty);
  return bad ? fail(fault(bad), { pos: bad.pos, cmdIdx: bad.idx }) : null;
};

const byIndex = (e) => [e.idx, e];
const cmdIn = (byIdx, idx) =>
  (byIdx[idx]?.e === 'cmd' ? byIdx[idx].cmd : null);
const OWNED = new Set(['run', 'sleep', 'call', 'send']);

// An issue by a fiber that does not own the command's operation.
const unowned = (P, byIdx) => (i) => {
  const c = cmdIn(byIdx, i.idx);
  const owner = own(P.ops, c?.op)?.fiber;
  return !!c && OWNED.has(c.c) && !!owner && i.fiber !== owner;
};

// Each journal index's first issuer and command in the attempt.
const firstIssuers = (a, byIdx) => {
  const first = {};
  const note = (i) => {
    if (!has(first, i.idx)) {
      first[i.idx] = { fiber: i.fiber, cmd: cmdIn(byIdx, i.idx) };
    }
  };
  a.iss.forEach(note);
  return first;
};

const prefixOk = (a, out) => {
  const ok = a.journalIn.length <= out.length && a.journalIn.every((e, i) => same(e, out[i]));
  return ok ? null : fail('journalIn is not a prefix of journalOut');
};

const orderOk = (a, out, byIdx) => {
  const issued = a.iss.filter((i) => i.pos <= a.cut);
  const notCmd = issued.find((i) => byIdx[i.idx] && byIdx[i.idx].e !== 'cmd');
  if (notCmd) return fail('issue names a journal entry that is no command', notCmd);
  const persisted = issued.filter((i) => byIdx[i.idx]?.e === 'cmd').map((i) => i.idx);
  const all = out.filter((e) => e.e === 'cmd' && !(e.cmd.c === 'cancelCall' && e.cmd.by === 'sdk'))
    .map((e) => e.idx);
  if (!(persisted.length <= all.length && persisted.every((v, i) => v === all[i]))) {
    return fail('issued commands are not the journal commands in order');
  }
  const inSet = new Set(a.journalIn.map((e) => e.idx));
  const missing = all.find((idx) => !inSet.has(idx) && !persisted.includes(idx));
  return missing === undefined ? null : fail('journal command not issued by this attempt', { idx: missing });
};

const issuerStable = (a, x, byIdx) => {
  const bad = a.iss.find((i) => {
    const c = byIdx[i.idx]?.e === 'cmd' ? byIdx[i.idx].cmd : null;
    return x.firsts.some((first) => {
      const f = first[i.idx];
      return f && f.cmd && c && same(f.cmd, c) && f.fiber !== i.fiber;
    });
  });
  return bad ? fail('replay issues a journal command from another fiber', bad) : null;
};

// =====================================================================
// S4: one race; only its members consumed, none skipped; one delivery a turn.
// Kept: the consumed entries' indices with their positions, the position
// of each command's first issue, each operation's first delivery and
// release, and the open turn's delivery count. Which command each index
// holds, and so which consumed entry is a result, an id or a deadline's
// completion, which run each deadline sleep belongs to, and which issue is
// an executor cancel, is journalOut's to say, as the predicate reads them
// (review mxv0g2vn-axsiar, R17: a journal command may differ from the
// trace's copy); so non-members and skips are judged at attemptEnd (R15
// allows the positions, judged against journalOut and the cut).

const firstPos = (map, key) => (has(map, key) ? map[key] : Infinity);

const deliverS4 = (a, e) => {
  setFirst(a.delAt, e.op, e.pos);
  if (!(e.pos < closing(a) && a.seg)) return;
  a.segDels += 1;
  if (a.segDels > 1) {
    hit(a, fail('two results delivered in one turn', { pos: e.pos }));
  }
};

const S4 = {
  mut: { issue: ['issuedAt'], deliver: ['delAt'], release: ['relAt'],
    consume: ['consIdx', 'cons'] },
  fresh: () => ({ issuedAt: {}, cons: [], consIdx: {}, delAt: {}, relAt: {},
    segDels: 0 }),
  event: (a, e) => {
    if (e.t === 'turn') a.segDels = 0;
    if (e.t === 'issue') setFirst(a.issuedAt, e.cmdIdx, e.pos);
    if (e.t === 'deliver') deliverS4(a, e);
    if (e.t === 'release') setFirst(a.relAt, e.op, e.pos);
    if (e.t === 'consume') consumeS4(a, e);
  },
  end: (a, item, P) => endS4(a, item.journalOut, P),
};

const RESULT_OF = new Set(['run', 'call', 'attach']);

// The first position of each executor cancel's target, as journalOut
// gives each issued command.
const cancelsIn = (a, journal) => {
  const at = {};
  const note = ([idx, pos]) => {
    const cmd = journalCmd(journal, Number(idx));
    if (!cmd || !isExecutorCancelCmd(cmd)) return;
    if (!(firstPos(at, cmd.target) <= pos)) setAt(at, cmd.target, pos);
  };
  Object.entries(a.issuedAt).forEach(note);
  return at;
};

// The attempt as journalOut gives it: each consume's entry and kind, each
// entry's kind, the deadline sleeps' runs and the executor's cancels.
const factsS4 = (a, journal, P) => ({ journal,
  cons: consumedIn(a.cons, journal), kindOf: journalKinds(journal),
  deadlineOf: Object.fromEntries(pairFromJournal(journal, P)),
  cancelAt: cancelsIn(a, journal) });

const endS4 = (a, journal, P) => {
  const F = factsS4(a, journal, P);
  return nonMemberS4(a, F) ?? skippedMember(a, F);
};

const consumeS4 = (a, e) => {
  if (has(a.consIdx, e.entryIdx)) {
    hit(a, fail('entry consumed twice', { idx: e.entryIdx }));
  } else a.consIdx[e.entryIdx] = e.pos;
  a.cons.push({ pos: e.pos, idx: e.entryIdx });
};

// The message for consuming a non-member of the race, else null. A deadline
// sleep stops being pending once its run's result is consumed (§7.3).
const nonMemberMsg = (a, F, c) => {
  if (c.cls.k === 'deadline') {
    const run = own(F.deadlineOf, c.entry.of);
    return run !== undefined && resultPosIn(F.cons, run) < c.pos
      ? "race consumed a deadline completion after its run's result" : null;
  }
  if (c.cls.k !== 'result' || c.cls.c === 'run') return null;
  return (firstPos(a.relAt, c.cls.op) < c.pos
    || firstPos(F.cancelAt, c.entry.of) < c.pos)
    ? 'race consumed a result of an operation that is not a member' : null;
};
const nonMemberS4 = (a, F) => {
  const msgs = F.cons.filter((c) => c.pos <= a.cut)
    .map((c) => nonMemberMsg(a, F, c));
  const msg = msgs.find(Boolean);
  return msg ? fail(msg) : null;
};

// A deadline sleep is a member while its run's result is neither consumed
// nor journaled before it.
const deadlineOpenS4 = (F, entry, t) => {
  const run = own(F.deadlineOf, entry.of);
  if (run === undefined) return false;
  const rn = runResult(F.journal, run);
  return !(resultPosIn(F.cons, run) < t) && !(rn && rn.idx < entry.idx);
};
// An awaited operation is a member until the root exits or it is
// delivered, released or cancelled.
const awaitedS4 = (a, F, entry, op, t) => (a.rootExit ?? Infinity) > t
  && !(firstPos(a.delAt, op) < t) && !(firstPos(a.relAt, op) < t)
  && !(firstPos(F.cancelAt, entry.of) < t);

const memberAt = (a, F, entry, t) => {
  if (!(firstPos(a.issuedAt, entry.of) < t)) return false;
  const cls = F.kindOf(entry.idx);
  if (cls.k === 'id' || cls.k === 'sample') return true;
  if (cls.k === 'deadline') return deadlineOpenS4(F, entry, t);
  if (cls.k !== 'result') return false;
  return cls.c === 'run' || awaitedS4(a, F, entry, cls.op, t);
};

const skippedMember = (a, F) => {
  const skips = (c) => F.journal.some((e) => e.e === 'notif'
    && e.idx < c.idx && !(firstPos(a.consIdx, e.idx) < c.pos)
    && memberAt(a, F, e, c.pos));
  const bad = a.cons.filter((c) => c.pos <= a.cut).find(skips);
  return bad ? fail('race consumed an entry past a member it skipped', bad)
    : null;
};

// =====================================================================
// S6: no blocked-handler violation while something is pending; quiet while
// frozen. Kept: the runs issued whose result is unconsumed, the calls and
// sends whose id is unconsumed, the consumed causes not yet taken by a turn
// (cancels count only before the root's exit and the freeze), and for each
// blocked violation the results then queued that a later turn could name.

// An sdkIssue is the SDK's own action, not the executor's.
const FREEZE_OK = new Set(['consume', 'abort', 'warn', 'done', 'settle',
  'propose', 'wrapper', 'sdkIssue']);

const quietFrozen = (a, e) => {
  if (a.freeze === null || e.pos <= a.freeze) return;
  if (!FREEZE_OK.has(e.t)) pend(a, e.pos, fail('executor acted while frozen', { t: e.t, pos: e.pos }));
  else if (e.t === 'abort' && e.cause !== 'deadline') pend(a, e.pos, fail('non-deadline abort while frozen'));
};

// What is pending at a blocked violation turns on journalOut: which
// commands are runs, calls and sends, which consumed entry is a command's
// result or the journal's first id (HISTORY.md, Terms, "Recorded"), and
// which is a cancel (R15; de-21: a result may be consumed before its
// command is issued, and the trace's copy of an entry may differ). So the
// monitor keeps, by journal index and in sorted order, the commands issued
// and the entries consumed (each with how often, and how often before the
// root's exit and the freeze), the count of journal turns and the entries
// they named, and at each blocked violation a snapshot of the first three;
// it judges every snapshot at the attempt's end (review mxuuxod1-uk8nkt
// F8: these sets are sorted and hold each index once).
const S6 = {
  fresh: () => ({ issued6: [], cons6: {}, turns6: 0, named6: [],
    blocked6: [] }),
  event: (a, e) => {
    quietFrozen(a, e);
    if (e.t === 'issue') a.issued6 = addTo(a.issued6, e.cmdIdx);
    if (e.t === 'consume') consumeS6(a, e);
    if (e.t === 'turn' && e.cause === 'journal') {
      a.turns6 += 1;
      a.named6 = addTo(a.named6, e.entryIdx);
    }
    if (e.t === 'violation' && e.kind === 'blocked') {
      a.blocked6 = [...a.blocked6,
        { issued: a.issued6, cons: a.cons6, turns: a.turns6 }];
    }
  },
  end: (a, item) => (a.blocked6.some(pendingS6(a, item.journalOut))
    ? fail(S6_PENDING) : null),
};

const S6_PENDING = 'blocked-handler violation while something is pending';

// One more consume of the entry, counting whether it came before the
// root's exit and the freeze.
const consumeS6 = (a, e) => {
  const was = own(a.cons6, e.entryIdx) ?? { n: 0, early: 0 };
  const early = a.rootExit === null && a.freeze === null ? 1 : 0;
  a.cons6 = { ...a.cons6,
    [e.entryIdx]: { n: was.n + 1, early: was.early + early } };
};

// Whether something was pending at the blocked violation `b`: a run with
// no result consumed, a call or send whose journal's first id was not
// consumed, or more causes consumed than journal turns taken (a cause is
// an entry some journal turn names, or a cancel consumed before the
// root's exit and the freeze).
const pendingS6 = (a, journal) => (b) => b.issued.some(runOpenS6(journal, b))
  || b.issued.some(idOpenS6(journal, b)) || queuedS6(a, journal, b);

const entryIn = (journal, k) => journal.find((x) => x.idx === k) ?? null;

// A run issued before `b` with no result consumed before it.
const runOpenS6 = (journal, b) => (i) => {
  const answers = (k) => entryIn(journal, k)?.e === 'notif'
    && entryIn(journal, k).of === i;
  return journalCmd(journal, i)?.c === 'run'
    && !Object.keys(b.cons).map(Number).some(answers);
};

// A call or send issued before `b` whose journal's first id was not
// consumed before it.
const idOpenS6 = (journal, b) => (i) =>
  CALLS.has(journalCmd(journal, i)?.c) && !has(b.cons, firstIdIn(journal, i));

// More causes consumed before `b` than journal turns taken by then.
const queuedS6 = (a, journal, b) => {
  const causes = (k) => (a.named6.includes(k) ? b.cons[k].n
    : Number(entryIn(journal, k)?.e === 'cancel') * b.cons[k].early);
  return Object.keys(b.cons).map(Number)
    .reduce((n, k) => n + causes(k), 0) > b.turns;
};

// =====================================================================
// S7: one cause per turn, the head of the cause queue.
// Kept: the count of first turns, the last cause index taken, the consumed
// entries (journal index, and whether it came before the root's exit and
// the freeze), the indices taken, the released operations, and one record
// per journal turn. S7's predicate classifies an entry, and the command it
// answers, from journalOut and judges only what happened within the cut;
// both are known only at the attempt's end (R15). So the monitor keeps,
// per journal turn, the indices it named and passed over and what the turn
// did, with the positions it must check against the cut, and judges every
// record at the end (de-21: the trace's copy of an entry may be forged,
// and a command's issue may come after its result was consumed).

// The kind of each journal entry, as journalOut gives it.
const cmdTable = (journal) => Object.fromEntries(journal
  .filter((e) => e.e === 'cmd')
  .map((e) => [e.idx, def({ c: e.cmd.c, op: e.cmd.op })]));
const journalKinds = (journal) => {
  const base = { cmd: {}, jin: cmdTable(journal) };
  const entryAt = (idx) => journal.find((x) => x.idx === idx) ?? null;
  return (idx) => classify(base, entryAt(idx));
};

// The consumes kept as { idx, pos }, each with its entry and kind as
// journalOut gives them.
const consumedIn = (cons, journal) => {
  const kindOf = journalKinds(journal);
  const withEntry = (c) => ({ ...c, cls: kindOf(c.idx),
    entry: journal.find((x) => x.idx === c.idx) ?? null });
  return cons.map(withEntry);
};

// Where the race first consumed a result of `op` (of a run, call or
// attach), or Infinity.
const resultPosIn = (cons, op) => Math.min(...cons
  .filter((c) => c.cls.k === 'result' && c.cls.op === op
    && RESULT_OF.has(c.cls.c)).map((c) => c.pos));

// Deadline sleeps paired with runs as journalOut lists them, by index:
// each with the nearest earlier run that declares a deadline and is not
// yet paired, else the nearest later one.
const pairFromJournal = (journal, P) => {
  const cmds = journal.filter((e) => e.e === 'cmd')
    .sort((x, y) => x.idx - y.idx);
  const runs = cmds.filter((e) => e.cmd.c === 'run'
    && own(P.ops, e.cmd.op)?.deadline !== undefined);
  const taken = [];
  const pickRun = (d) => {
    const free = runs.filter((r) => !taken.includes(r.cmd.op));
    return free.filter((r) => r.idx < d.idx).at(-1)
      ?? free.find((r) => r.idx > d.idx);
  };
  const pairOne = (pairs, d) => {
    const run = pickRun(d);
    if (!run) return pairs;
    taken.push(run.cmd.op);
    return [...pairs, [d.idx, run.cmd.op]];
  };
  return cmds.filter((e) => e.cmd.c === 'sleep' && e.cmd.op === 'deadline')
    .reduce(pairOne, []);
};

// Where the race first consumed the completion of `op`'s deadline sleep.
const deadlinePosIn = (cons, pairs, op) => {
  const ofOp = (c) => c.cls.k === 'deadline'
    && pairs.some(([idx, run]) => idx === c.entry.of && run === op);
  return Math.min(...cons.filter(ofOp).map((c) => c.pos));
};

const S7 = {
  mut: { release: ['rel'], consume: ['queue'], turn: ['taken'] },
  fresh: () => ({ firsts: 0, lastCause: null, queue: [], taken: [],
    rel: [], t7: [] }),
  event: (a, e) => {
    // Kept sorted, as the turn records copy it (review mxw08leq-tyoks6 F4).
    if (e.t === 'release') a.rel = addTo(a.rel, e.op);
    if (e.t === 'consume') {
      a.queue.push({ idx: e.entryIdx,
        early: a.rootExit === null && a.freeze === null });
    }
    if (e.t === 'turn') turnS7(a, e);
    const outside = a.seg?.cause !== 'journal';
    if (e.t === 'deliver' && e.pos < closing(a) && outside) {
      pend(a, e.pos, fail('delivery outside a journal turn', { pos: e.pos }));
    }
  },
  turnEnd: (a, seg, P, x, nextPos) => turnEndS7(a, seg, nextPos),
  end: (a, item) => endS7(a, journalKinds(item.journalOut), item.journalOut),
};

// Checks on a turn's cause, before any record: S7 judges only events
// within the cut, so each failure waits on the cut at its own event.
const firstTurnS7 = (a, e, at) => {
  if (e.cause === 'first') {
    a.firsts += 1;
    if (a.firsts > 1) at('two first turns');
  } else if (a.nSeg === 1) at('the first turn has another cause');
  if (e.cause === 'local' && e.pos < closing(a)) {
    at('local turn while the attempt is open');
  }
};

const turnS7 = (a, e) => {
  const at = (msg, detail) => pend(a, e.pos, fail(msg, detail));
  firstTurnS7(a, e, at);
  if (e.cause !== 'journal') return;
  if (e.pos >= closing(a)) { at('journal turn during closing'); return; }
  if (e.entryIdx === undefined) { at('journal turn names no cause'); return; }
  if (a.lastCause !== null && !(e.entryIdx > a.lastCause)) {
    at('turns took causes out of queue order');
  }
  a.lastCause = e.entryIdx;
  const passed = a.queue.filter(passedOver(a, e.entryIdx));
  const consumed = a.queue.some((q) => q.idx === e.entryIdx);
  a.taken.push(e.entryIdx);
  if (!consumed) { at('turn names an entry not consumed before it'); return; }
  a.t7 = [...a.t7, { pos: e.pos, idx: e.entryIdx, passed, rel: [...a.rel] }];
};
const passedOver = (a, idx) => (q) => q.idx < idx && !a.taken.includes(q.idx);

// What a recorded turn did, once it ends: its first delivery (a second one
// fails where it happened), its issues, whether closing latched in it, and
// where it became complete.
const turnEndS7 = (a, seg, nextPos) => {
  const r = a.t7.at(-1);
  if (seg.cause !== 'journal' || r?.pos !== seg.start) return;
  if (seg.dels.length > 1) {
    pend(a, seg.dels[1].pos,
      fail('two deliveries in one turn', { turn: seg.start }));
  }
  const del = seg.dels[0] ?? null;
  const latch = closing(a) >= seg.start && closing(a) < nextPos;
  const complete = completeFrom(seg, nextPos);
  const done = { del: del && { op: del.op, pos: del.pos },
    issues: seg.issues.map(({ pos, idx }) => ({ pos, idx })),
    latchAt: latch ? closing(a) : null,
    completeAt: Number.isFinite(complete) ? complete : null };
  a.t7 = [...a.t7.slice(0, -1), { ...r, ...done }];
};

// The earliest recorded turn within the cut that fails, judged with the
// kinds journalOut gives.
const endS7 = (a, kindOf, journal) => {
  const inCut = (r) => r.pos <= a.cut;
  return a.t7.filter(inCut).map(judgeS7(a, kindOf, journal))
    .find((f) => f !== null) ?? null;
};

// A queued cause ahead of the turn's own that had no turn: a cancel
// consumed before the root's exit and the freeze, or a result whose
// operation was not released before the turn.
const skippedS7 = (kindOf, r) => r.passed.some((q) => {
  const c = kindOf(q.idx);
  return (c.k === 'cancel' && q.early)
    || (c.k === 'result' && !r.rel.includes(c.op));
});

const judgeS7 = (a, kindOf, journal) => (r) => {
  if (skippedS7(kindOf, r)) {
    return fail('turn skipped a queued cause', { turn: r.pos });
  }
  const c = kindOf(r.idx);
  if (!['cancel', 'result'].includes(c.k)) {
    return fail('turn caused by an entry that is no cause', { turn: r.pos });
  }
  const complete = r.completeAt !== null && r.completeAt <= a.cut;
  if (!complete || actedS7(a, r, c, journal)) return null;
  return fail('turn did not act on the head of the cause queue',
    { turn: r.pos });
};

// Whether a complete journal turn acted on its cause, counting only what
// happened within the cut: a cancel's turn delivers nothing; a result's
// turn delivers it, issues its sleep's next link, or latches closing
// before any delivery (owner ruling R20).
const actedS7 = (a, r, c, journal) => {
  const del = r.del && r.del.pos <= a.cut ? r.del.op : null;
  if (c.k === 'cancel') return del === null;
  if (del !== null) return del === c.op;
  const nextLink = (i) => {
    const cmd = journalCmd(journal, i.idx);
    return i.pos <= a.cut && cmd?.c === 'sleep' && cmd.op === c.op;
  };
  return (r.latchAt !== null && r.latchAt <= a.cut) || r.issues.some(nextLink);
};

// =====================================================================
// S8: the clock. Kept: whether an overflow violation voids the attempt,
// the largest and first applied samples, the upper bound on L so far, the
// open sleep links of each operation (length, anchor, and the turn and true
// time that issued them), the open turn's candidate exact anchor, and, for
// P5, the reads (L, last true time, links credited) and the running E and
// lead. Every failure is held until attemptEnd, where an overflow voids it.

const MAX_LINK = 2 ** 31 - 1;

const clockFresh = () => ({ overflow: false, maxS: null, firstS: null, bound: null, lastTrue: null,
  links: {}, credited: 0, segL: null, segSettled: null, unanchored: [],
  reads: [], E: 0, lead: 0, noLead: false, ttDown: false, releasedSleep: false });

// Exact anchor: the first clock read in a turn after its last sample and
// delivery. Links issued in the turn take it when the turn closes, else the
// bound at their issue.
const sampleClock = (a, e) => {
  if (a.segFirstTrue == null) settleLeads(a, e.trueTime);
  a.segFirstTrue ??= e.trueTime;
  if (a.lastTrue !== null && e.trueTime < a.lastTrue) a.ttDown = true;
  a.maxS = Math.max(a.maxS ?? -Infinity, e.reading);
  a.firstS ??= e.reading;
  a.bound = Math.max(a.bound ?? -Infinity, e.reading);
  a.lastTrue = e.trueTime;
  a.E = Math.max(a.E, e.reading - e.trueTime);
  a.segSettled = e.pos;
  a.segL = null;
};

const deliverClock = (a, e) => {
  a.segSettled = e.pos;
  a.segL = null;
  if (has(a.links, e.op)) credit(a, e.op);
};

const isSleepLink = (cmd) => cmd.c === 'sleep' && cmd.op !== 'deadline';

const issueClock = (a, e) => {
  const op = e.cmd.op;
  credit(a, op);
  const link = { ms: e.cmd.ms, anchor: null, closed: false,
    boundAt: a.bound, issueTrue: a.segFirstTrue ?? 'wait' };
  const links = [...(own(a.links, op) ?? []), link];
  setAt(a.links, op, links);
  a.unanchored.push({ op, i: links.length - 1 });
};

// The clock facts each event type writes; an event has one type, so the
// steps never meet (review mxuuxod1-uk8nkt F7: one step per type keeps
// the dispatch within the house limits).
const violationClock = (a, e) => {
  if (e.kind === 'overflow') a.overflow = true;
};
const turnClock = (a) => {
  closeAnchors(a);
  unsettledLeads(a);
  a.segSettled = -1;
  a.segFirstTrue = null;
};
const linkClock = (a, e) => {
  if (isSleepLink(e.cmd)) issueClock(a, e);
};
const readClock = (a, e) => {
  if (a.segSettled != null && a.segL === null) a.segL = e.L;
};
const CLOCK_STEPS = { violation: violationClock, turn: turnClock,
  sample: (a, e) => sampleClock(a, e), deliver: (a, e) => deliverClock(a, e),
  issue: linkClock, clock: readClock };

const clockEvent = (a, e) => own(CLOCK_STEPS, e.t)?.(a, e);

// A link's anchor is fixed when its turn closes; with no exact anchor and
// no bound at its issue (no sample yet) it stays null, which counts as no
// bound at all, as the predicate's -Infinity does (de-21).
const closeAnchors = (a) => {
  const anchor = ({ op, i }) => {
    const link = own(a.links, op)?.[i];
    if (link && !link.closed) {
      link.anchor = a.segL ?? link.boundAt;
      link.closed = true;
    }
  };
  a.unanchored.forEach(anchor);
  a.unanchored = [];
  a.segL = null;
};

// Credits one link: the bound grows to its anchor plus its length, and the
// lead to its length less the true time that passed since its issue.
const creditLink = (a) => (link) => {
  const anchor = link.closed ? link.anchor : a.segL ?? link.boundAt;
  if (anchor !== null) {
    a.bound = Math.max(a.bound ?? -Infinity, anchor + link.ms);
  }
  a.credited += 1;
  leadOfLink(a, link);
};

// A link's lead is measured between the first samples of the turns that
// issued and credited it, wherever in those turns they lie, as P5's
// predicate measures it (R17's long run: a sample moved after a credit).
// One that a turn's sample has not yet settled ("wait") waits for it; a
// turn with no sample leaves its links with no lead.
const leadOfLink = (a, link) => {
  if (link.issueTrue === null) { a.noLead = true; return; }
  if (link.issueTrue === 'wait' || a.segFirstTrue == null) {
    a.leadWait = [...a.leadWait ?? [],
      { ms: link.ms, issueTrue: link.issueTrue }];
    return;
  }
  a.lead = Math.max(a.lead, link.ms - (a.segFirstTrue - link.issueTrue));
};
// The turn's first sample, at true time `T`, settles what waited for it.
const settleLeads = (a, T) => {
  const settle = (link) => {
    if (link.issueTrue === 'wait') link.issueTrue = T;
  };
  Object.values(a.links).flat().forEach(settle);
  const leadOf = (w) => w.ms - (T - (w.issueTrue === 'wait' ? T
    : w.issueTrue));
  a.lead = Math.max(a.lead, ...(a.leadWait ?? []).map(leadOf));
  a.leadWait = [];
};
// The turn ends: what still waits for its sample has no lead.
const unsettledLeads = (a) => {
  if ((a.leadWait ?? []).length) a.noLead = true;
  a.leadWait = [];
  const unsettle = (link) => {
    if (link.issueTrue === 'wait') link.issueTrue = null;
  };
  Object.values(a.links).flat().forEach(unsettle);
};

const credit = (a, op) => {
  (own(a.links, op) ?? []).forEach(creditLink(a));
  setAt(a.links, op, []);
};

const CLOCK_MUT = { turn: ['links:3'], sample: ['links:3'],
  issue: ['links:3', 'unanchored', 'iss3', 'ownIssued'], deliver: ['links:3'],
  clock: ['reads'], consume: ['cons3'], release: ['rel'] };
const clockMonitor = (id, check) => monitor(id, {
  mut: CLOCK_MUT,
  fresh: clockFresh,
  event: (a, e, P) => {
    if (e.t === 'turn') a.segHasSample = false;
    if (e.t === 'sample') a.segHasSample = true;
    clockEvent(a, e, P);
    check.event?.(a, e, P);
  },
  turnEnd: check.turnEnd,
  voids: (a) => a.overflow,
  deferHits: true,
  end: (a, item, P) => a.clockFail ?? check.end?.(a, item, P) ?? null,
});

const clockFail = (a, f) => { if (!a.clockFail) a.clockFail = f; };

const P2 = clockMonitor('S8.P2', {
  event: (a, e) => {
    if (e.t !== 'clock') return;
    if (a.lastL !== undefined && e.L < a.lastL) clockFail(a, fail('L decreased'));
    a.lastL = e.L;
  },
});

const P4 = clockMonitor('S8.P4', {
  event: (a, e) => {
    if (e.t === 'clock' && a.maxS !== null && e.L < a.maxS) clockFail(a, fail('L below an applied sample'));
  },
});

const withinBound = (a, L) => {
  if (!Number.isInteger(L)) return fail('L is not an integer');
  if (a.firstS !== null && L < a.firstS) return fail('L below the first sample');
  return L > a.bound ? fail('L above max(samples, anchor + d of credited links)', { L, bound: a.bound }) : null;
};

const P6 = clockMonitor('S8.P6', {
  event: (a, e) => {
    if (e.t !== 'clock' || a.maxS === null) return;
    const f = withinBound(a, e.L);
    if (f) clockFail(a, f);
  },
});

const P5 = clockMonitor('S8.P5', {
  event: (a, e) => {
    if (e.t === 'clock' && a.maxS !== null) {
      a.reads.push({ L: e.L, lastTrue: a.lastTrue, credited: a.credited });
    }
  },
  end: (a) => {
    if (a.ttDown || a.noLead || (a.leadWait ?? []).length) return null;
    const E = Math.max(0, a.E);
    const lead = Math.max(0, a.lead);
    const bad = a.reads.find((r) => r.L > r.lastTrue + E + lead * r.credited);
    return bad ? fail('L above true time + E + leads', bad) : null;
  },
});

// P3: the links of a delivered sleep sum to its rounded duration, each in
// range, each issued after the previous one's result was consumed and its
// own turn sampled. Which commands are a sleep's links, and which entry is
// a link's result, is journalOut's to say, as P3's predicate reads it
// (R15; de-21: a link's issue in the trace may be missing, late or
// another attempt's). So the monitor keeps each command's first issue
// (with whether its turn had sampled by then), each entry's first consume
// and the sleeps delivered, and judges them at the attempt's end.
const EARLY_LINK_MSG = 'next link issued before the previous link was credited';

const issueP3 = (a, e) => setFirst(a.iss3, e.cmdIdx,
  { pos: e.pos, sampled: !!a.seg && !!a.segHasSample });

const P3 = clockMonitor('S8.P3P9', {
  event: (a, e, P) => {
    a.iss3 ??= {};
    a.cons3 ??= {};
    a.dels3 ??= [];
    if (e.t === 'issue') issueP3(a, e);
    if (e.t === 'consume') setFirst(a.cons3, e.entryIdx, e.pos);
    if (e.t === 'deliver' && own(P.ops, e.op)?.s === 'sleep') {
      a.dels3 = addTo(a.dels3, e.op);
    }
  },
  end: (a, item, P) => a.dels3.map((op) =>
    linksP3(a, item.journalOut, op, own(P.ops, op))).find((f) => f) ?? null,
});

// One delivered sleep, operation `op` with statement `st`, against its
// links in journalOut.
const linksP3 = (a, journal, op, st) => {
  const links = journal.filter((e) => e.e === 'cmd' && isSleepLink(e.cmd)
    && e.cmd.op === op);
  const total = links.reduce((sum, e) => sum + e.cmd.ms, 0);
  const rounded = Math.ceil(st.ms);
  if (total !== rounded) {
    return fail('links do not sum to the duration', { op });
  }
  const outOfRange = (e) => e.cmd.ms < 1 || e.cmd.ms > MAX_LINK;
  if (rounded > 0 && links.some(outOfRange)) {
    return fail('link length out of range');
  }
  return links.slice(1).some(creditedLate(a, journal, links))
    ? fail(EARLY_LINK_MSG) : null;
};

// Link j + 1 came before link j's result was consumed, or before its own
// turn applied a sample.
const creditedLate = (a, journal, links) => (next, j) => {
  const notif = journal.find((e) => e.e === 'notif' && e.of === links[j].idx);
  const iss = has(a.iss3, next.idx) ? a.iss3[next.idx] : null;
  const consumed = !!notif && !!iss && has(a.cons3, notif.idx)
    && a.cons3[notif.idx] < iss.pos;
  return !(consumed && iss.sampled);
};

// P7: each delivery before closing follows a sample its own turn issued.
// Kept: the samples issued in the open turn and whether one was applied.
const P7 = clockMonitor('S8.P7', {
  event: (a, e) => {
    if (e.t === 'turn') { a.ownIssued = []; a.firstSample = null; }
    if (e.t === 'issue') (a.ownIssued ??= []).push(e.cmdIdx);
    if (e.t === 'sample' && a.seg && a.firstSample === null) {
      a.firstSample = { own: (a.ownIssued ?? []).includes(e.cmdIdx) };
      a.ownApplied = a.firstSample.own;
    }
    if (e.t === 'deliver' && e.pos < closing(a) && !(a.seg && a.firstSample?.own)) {
      clockFail(a, fail('delivery without a sample of its own turn'));
    }
  },
});

// P8: one sample per journal or first turn, issued by it; none in a local
// turn; a released operation never delivered or continued; and reads after
// a released sleep within the P6 bound. Kept: the released operations, the
// open turn's summary, and the first failure pending on the cut.
// A command issued once something was released, with what was released
// before it: whether it continued a released sleep turns on the command
// journalOut holds at its index, as P8's predicate reads it (de-21: an
// issue that never reached the journal continues nothing).
const LATE_MSG = 'released operation delivered or continued';
const releaseP8 = (a, e, P) => {
  if (a.rel.includes(e.op)) return;
  // Kept sorted, as the late-issue records copy it (review mxw08leq-tyoks6
  // F4).
  a.rel = addTo(a.rel, e.op);
  if (own(P.ops, e.op)?.s === 'sleep') a.releasedSleep = true;
};
const continuedP8 = (a, item) => a.lateIssues.some((x) => {
  const cmd = journalCmd(item.journalOut, x.idx);
  return !!cmd && isSleepLink(cmd) && x.rel.includes(cmd.op);
});

// A read after a released sleep stays within the P6 bound.
const readP8 = (a, e) => {
  const f = a.releasedSleep && a.maxS !== null ? withinBound(a, e.L) : null;
  if (f) clockFail(a, f);
};

const P8 = clockMonitor('S8.P8', {
  event: (a, e, P) => {
    a.rel ??= [];
    a.lateIssues ??= [];
    if (e.t === 'release') releaseP8(a, e, P);
    if (e.t === 'deliver' && a.rel.includes(e.op)) {
      clockFail(a, fail(LATE_MSG));
    }
    if (e.t === 'issue' && a.rel.length) {
      a.lateIssues = [...a.lateIssues, { idx: e.cmdIdx, rel: [...a.rel] }];
    }
    if (e.t === 'clock') readP8(a, e);
  },
  end: (a, item) => (continuedP8(a, item) ? fail(LATE_MSG) : null),
  turnEnd: (a, seg, P, x, nextPos) => {
    const n = seg.samples.length;
    if (seg.cause === 'local') {
      if (n) pend(a, seg.start, fail('local turn sampled'));
      return;
    }
    if (n > 1) pend(a, seg.start, fail('turn without exactly one sample'));
    if (n === 0) pend(a, nextPos, fail('turn without exactly one sample'));
    const issuedHere = (s) => seg.issues.some((i) => i.idx === s.cmdIdx);
    if (!seg.samples.every(issuedHere)) {
      pend(a, seg.start, fail('turn applied a sample another turn issued'));
    }
  },
});

// =====================================================================
// S11: only race members awaited; closing issues only cancels.
// Kept: the commands issued so far, the released operations, the issues
// that were not executor cancels (index and position: whether they were
// after the cut, and persisted, is known only at attemptEnd), and whether
// a delivery came after closing and whether a refused start was recorded.

// Whether a consumed entry answers a command, and which, is journalOut's to
// say (R15; de-21: the trace's copy of an entry may differ from it). So
// each consume is kept, with each command's first issue, until the end.
const S11 = {
  mut: { issue: ['others', 'issuedAt'], release: ['rel'] },
  fresh: () => ({ issuedAt: {}, rel: [], others: [], cons11: [],
    lateDeliver: false, refused: false }),
  event: (a, e) => {
    if (e.t === 'issue') issueS11(a, e);
    if (e.t === 'consume') {
      a.cons11 = [...a.cons11, { idx: e.entryIdx, pos: e.pos }];
    }
    if (e.t === 'release' && !a.rel.includes(e.op)) a.rel.push(e.op);
    if (e.t === 'deliver') deliverS11(a, e);
    if (e.t === 'violation' && e.kind === 'refusedAtClosing') a.refused = true;
  },
  end: (a, item) => closingIssuesOnlyCancels(a, item.journalOut)
    ?? awaitedUnissued(a, item.journalOut) ?? lateS11(a),
};

const deliverS11 = (a, e) => {
  if (a.rel.includes(e.op)) {
    hit(a, fail('result of a retired handle reached a fiber'));
  }
  if (e.pos >= closing(a)) a.lateDeliver = true;
};
const lateS11 = (a) => (a.lateDeliver && !a.refused
  ? fail('delivery after closing latched') : null);

// Every issue is kept: whether it is an executor cancel is the journal
// command's to say, at the end, not the trace's copy (review
// mxv0g2vn-axsiar F6).
const issueS11 = (a, e) => {
  setFirst(a.issuedAt, e.cmdIdx, e.pos);
  a.others.push({ pos: e.pos, idx: e.cmdIdx,
    closing: e.pos >= closing(a) });
};

// A consumed notification whose command this attempt had not yet issued.
const awaitedUnissued = (a, journal) => {
  const unissued = (c) => {
    const entry = journal.find((x) => x.idx === c.idx);
    return entry?.e === 'notif'
      && !(has(a.issuedAt, entry.of) && a.issuedAt[entry.of] < c.pos);
  };
  return a.cons11.some(unissued)
    ? fail('race awaited a command this attempt had not issued') : null;
};

const isExecutorCancelCmd = (cmd) => cmd.c === 'cancelCall'
  && cmd.by === 'executor';
const closingIssuesOnlyCancels = (a, journal) => {
  const notCancel = (o) => {
    const cmd = journalCmd(journal, o.idx);
    return !!cmd && !isExecutorCancelCmd(cmd);
  };
  const bad = a.others.find((o) => (o.closing || o.pos > a.cut)
    && notCancel(o));
  return bad ? fail('command issued after closing latched', bad) : null;
};

// =====================================================================
// S12: journal order. Which consumed entry is a result, and of which
// operation, is journalOut's to say (R15; de-21: the command a result
// answers may be issued after it is consumed, or not at all), and so is
// the value a delivery must match. So the monitor keeps, until the
// attempt's end, the entries consumed, the journal turns, the deliveries
// before closing (operation, value and the turn's entry), the first
// release of each operation and the root's cancel interrupt, each with
// the position the end's judgment needs; and it judges at once what the
// trace alone settles: consume order and the deliveries never allowed.

const S12 = {
  mut: { release: ['relAt'] },
  fresh: () => ({ lastIdx: null, rel: [], relAt: {}, rootCancel: null,
    cons12: [], turns12: [], dels: [] }),
  event: (a, e, P) => {
    if (e.t === 'release') releaseS12(a, e);
    if (e.t === 'consume') consumeS12(a, e);
    if (e.t === 'turn' && e.cause === 'journal') {
      a.turns12 = [...a.turns12, { pos: e.pos, idx: e.entryIdx }];
    }
    if (e.t === 'interrupt') interruptS12(a, e, P);
    if (e.t === 'deliver') deliverS12(a, e);
  },
  end: (a, item) => endS12(a, item.journalOut),
};

// The root's first cancel interrupt.
const interruptS12 = (a, e, P) => {
  const rootCancel = e.fiber === P.root && e.cause === 'cancel';
  if (rootCancel && a.rootCancel === null) a.rootCancel = e.pos;
};

const releaseS12 = (a, e) => {
  if (!a.rel.includes(e.op)) a.rel = [...a.rel, e.op];
  setFirst(a.relAt, e.op, e.pos);
};

const S12_ORDER = 'entries consumed out of journal order';

const consumeS12 = (a, e) => {
  if (a.lastIdx !== null && e.entryIdx <= a.lastIdx) {
    pend(a, e.pos, fail(S12_ORDER));
  }
  a.lastIdx = e.entryIdx;
  a.cons12 = [...a.cons12, { idx: e.entryIdx, pos: e.pos }];
};

// The end's judgment, in the predicate's order: a turn for a dropped
// result, the deliveries against the results consumed, and the root's
// cancel interrupt against the deliveries.
const endS12 = (a, journal) => {
  const kindOf = journalKinds(journal);
  const cons = a.cons12.map((c) => ({ ...c, cls: kindOf(c.idx) }));
  const matched = matchAllS12(a, cons);
  return droppedS12(a, cons) ?? deliveredS12(matched, journal)
    ?? interruptOrderS12(a, cons, matched);
};

// A journal turn whose cause is a result of an operation released before
// the turn began.
const droppedS12 = (a, cons) => {
  const dropped = (t) => {
    const c = cons.find((x) => x.idx === t.idx && x.pos < t.pos);
    const op = c?.cls.k === 'result' ? c.cls.op : null;
    return op !== null && has(a.relAt, op) && a.relAt[op] < t.pos;
  };
  return a.turns12.some(dropped)
    ? fail('turn for a result whose fiber stopped awaiting it') : null;
};

// Each delivery before closing with the consumed result it takes: its
// turn's cause when that is a result of the delivered operation, else the
// latest consumed result of the operation that no earlier delivery took.
const matchAllS12 = (a, cons) => {
  const used = [];
  const isResultOf = (d) => (c) => c.pos < d.pos && c.cls.k === 'result'
    && c.cls.op === d.op;
  const matchOne = (d) => {
    const cause = d.turn === null ? null
      : cons.find((c) => c.idx === d.turn && c.pos < d.pos) ?? null;
    const fromTurn = cause && isResultOf(d)(cause) ? cause : null;
    const found = fromTurn ?? [...cons].reverse()
      .find((c) => isResultOf(d)(c) && !used.includes(c.idx)) ?? null;
    if (found) used.push(found.idx);
    return { ...d, idx: found?.idx ?? null };
  };
  return a.dels.map(matchOne);
};

const deliveredS12 = (matched, journal) => {
  if (matched.some((d) => d.idx === null)) return fail(S12_MSG.unconsumed);
  const differs = (d) => !same(d.value,
    journal.find((e) => e.idx === d.idx)?.value);
  if (matched.some(differs)) return fail(S12_MSG.value);
  const backwards = (d, k) => k > 0 && d.idx < matched[k - 1].idx;
  return matched.some(backwards) ? fail(S12_MSG.order) : null;
};

// The first cancel consumed as a cause (before the root's exit and the
// freeze, or named by a journal turn) splits the deliveries: those of
// earlier entries come before the root's cancel interrupt, the rest after.
const interruptOrderS12 = (a, cons, matched) => {
  const limit = Math.min(a.rootExit ?? Infinity, a.freeze ?? Infinity);
  const named = (c) => a.turns12.some((t) => t.idx === c.idx);
  const cancel = cons.find((c) => c.cls.k === 'cancel'
    && (c.pos < limit || named(c)));
  if (!cancel || a.rootCancel === null) return null;
  const bad = matched.find((d) => (d.idx < cancel.idx)
    !== (d.pos < a.rootCancel));
  return bad ? fail('root interrupted out of journal order') : null;
};

const S12_MSG = {
  id: 'invocation id delivered to a fiber',
  deadline: 'deadline completion delivered',
  released: 'result delivered after its fiber stopped awaiting it',
  unconsumed: 'delivery of a result the race never consumed',
  value: 'delivered value differs from the journal',
  order: 'results delivered out of journal order',
};

// A delivery: an id, a deadline completion and a result delivered after
// its operation was released fail at once; one before closing is kept for
// the end, with its turn's entry when the turn is a journal turn.
const deliverS12 = (a, e) => {
  if (isId(e.value)) hit(a, fail(S12_MSG.id));
  if (e.op === 'deadline') hit(a, fail(S12_MSG.deadline));
  if (a.rel.includes(e.op)) hit(a, fail(S12_MSG.released));
  if (e.pos >= closing(a)) return;
  const turn = a.seg?.cause === 'journal' ? a.seg.entryIdx : null;
  a.dels = [...a.dels, { pos: e.pos, op: e.op, value: e.value, turn }];
};

// =====================================================================
// S13: one cancellation, one interruption of the root. Kept: whether a
// cancel was consumed, how many cancel turns began (the open turn's being
// the first or a later one), whether the root was interrupted by the
// cancellation, the first cancel turn's summary until it is judged.

// The four parts (approved design §2.1, revised for 3f0cf20 and ruling 6).
// Kept: the consumed cancel entries, K1's entry and the state of its work
// (open, closed, frozen, whether a child's exit interrupt came before it),
// the cancel interrupts counted, the later cancel turns' entries and the
// entries events named, whether the open turn is K1 or a later cancel's
// and whether its work is open, and the SDK's signals.
const LATER_MSG = 'a later cancel signal changed what handler code observes';
const S13_INERT = new Set(['sample', 'wrapper', 'enter', 'refuse', 'done',
  'settle', 'propose', 'warn', 'freeze']);
const stopsAt = (end) => !['output', 'suspended'].includes(end.kind)
  || end.detail === 'mismatch';

// A statement's failure, unless its part is in `off` (gate integrity): a
// null position records it at once (hit); a position holds it on the cut.
const partFail = (off) => (part, a, pos, f) => {
  if (off.has(part)) return;
  if (pos === null) hit(a, f);
  else pend(a, pos, f);
};

// S13 with the parts in `off` removed (part1 to part4, sends, sdk, as the
// predicate names them). Which consumed entries are cancel signals is
// journalOut's to say, as S13's predicate reads it (R15; de-21: the trace's
// copy of an entry may be forged), and that decides which turn is K1 and
// which are later cancels. So parts 1 to 3 and the sends part are judged
// at the attempt's end, from what the monitor kept: the first consume of
// each entry; each journal turn whose entry was consumed before it, with
// the start and end of its work and the first event in that work that
// handler code causes; the cancel interrupts; the first exit interrupt;
// the first event naming each turn; and the issues. These positions are
// kept only for the end's judgment and the cut. The parts are judged in
// the predicate's order.
const S13of = (off) => ({
  mut: { sdkIssue: ['sdkSignals'], consume: ['cons13'],
    ...Object.fromEntries(['deliver', 'interrupt', 'release', 'issue']
      .map((t) => [t, ['named']])) },
  fresh: () => ({ sdkSignals: [], cons13: {}, t13: [], cints: [],
    exitAt: null, named: {}, iss13: [], absorbed: null }),
  event: (a, e, P) => {
    trackS13(a, e, P);
    workS13(a, e);
    absorbedS13(a, e);
  },
  end: (a, item, P) => endS13(off, a, item, P),
});

// What S13 notes of an event: the SDK's signals, the first consume of
// each entry, the issues, the interrupts and the first event naming each
// turn.
const interruptS13 = (a, e, P) => {
  if (e.cause === 'exit') a.exitAt ??= e.pos;
  if (e.cause === 'cancel') {
    a.cints = [...a.cints, { pos: e.pos, root: e.fiber === P.root }];
  }
};
const TRACK13 = {
  sdkIssue: (a, e) => {
    if (!a.sdkSignals.includes(e.signalIdx)) a.sdkSignals.push(e.signalIdx);
  },
  consume: (a, e) => setFirst(a.cons13, e.entryIdx, e.pos),
  issue: (a, e) => { a.iss13 = [...a.iss13, { idx: e.cmdIdx, pos: e.pos }]; },
  interrupt: interruptS13,
};

const trackS13 = (a, e, P) => {
  own(TRACK13, e.t)?.(a, e, P);
  const ref = namedRef(e);
  if (typeof ref === 'number') setFirst(a.named, ref, e.pos);
};

const setLast13 = (a, patch) => {
  a.t13 = [...a.t13.slice(0, -1), { ...a.t13.at(-1), ...patch }];
};

// A turn's work runs from its first sample to the next consume or turn.
// The record's work closes there, or notes its first event that handler
// code causes; a journal turn whose entry was consumed before it opens a
// record, since journalOut may make it a cancel turn.
const WORK_ENDS = new Set(['consume', 'turn']);

// The open work closes at a consume or turn; else its first loud event.
const inWork13 = (a, e, r) => {
  if (WORK_ENDS.has(e.t)) setLast13(a, { we: e.pos });
  else if (r.loud === null && !inertS13(r.idx, e)) {
    setLast13(a, { loud: e.pos });
  }
};

// Whether a sample now is the first of record `r`'s turn: `r` is the open
// turn's record and has no sample yet.
const firstSampleOf = (a, r) => !!r && r.ws === null
  && a.seg?.start === r.pos;

const openRecord13 = (a, e) => {
  if (e.cause !== 'journal' || !has(a.cons13, e.entryIdx)) return;
  a.t13 = [...a.t13, { pos: e.pos, idx: e.entryIdx, ws: null, we: null,
    loud: null }];
};

const workS13 = (a, e) => {
  const r = a.t13.at(-1);
  if (r && r.ws !== null && r.we === null) inWork13(a, e, r);
  if (e.t === 'sample' && firstSampleOf(a, r)) setLast13(a, { ws: e.pos });
  if (e.t === 'turn') openRecord13(a, e);
};

// Part 4's second half: what an event after the root's exit would take.
const absorbedS13 = (a, e) => {
  if (a.absorbed || a.rootExit === null || e.pos <= a.rootExit) return;
  const why = absorbedKind(e);
  if (why) a.absorbed = fail(S13_ABSORBED[why]);
};

// The cancel turns within the cut, in order, as journalOut makes them,
// each with its work cut at end.at (null if it applied no sample).
const cancelTurnsS13 = (a, journal) => {
  const isCancel = (r) => journal.find((x) => x.idx === r.idx)?.e === 'cancel';
  const work = (r) => (r.ws === null ? null
    : { start: r.ws, end: Math.min(r.we ?? a.pos, a.cut + 1) });
  const withWork = (r) => ({ ...r, work: work(r) });
  return a.t13.filter((r) => r.pos <= a.cut && isCancel(r)).map(withWork);
};

const endS13 = (off, a, item, P) => {
  const journal = item.journalOut;
  const turns = cancelTurnsS13(a, journal);
  const judge = {
    part1: () => part1S13(a, turns[0]?.work ?? null, item.end),
    part2: () => part2S13(a, turns),
    part3: () => part3S13(turns),
    sends: () => sendsS13(a, journal, P),
    sdk: () => sdkPartS13(journal),
    part4: () => onlyFirstSignal(a, journal) ?? a.absorbed,
  };
  const step = (f, part) => f ?? (off.has(part) ? null : judge[part]());
  return S13_ORDER.reduce(step, null);
};
const S13_ORDER = ['part1', 'part2', 'part3', 'sends', 'sdk', 'part4'];

// Part 1: K1's work interrupts the root once, unless the attempt stops
// there first; no cancel interrupt anywhere else, and none at all once a
// child's exit interrupt shows the root's body ended.
const part1S13 = (a, k1, end) => {
  const all = a.cints.filter((x) => x.pos <= a.cut);
  const exitFirst = a.exitAt !== null && a.exitAt < (k1?.start ?? Infinity);
  const msg = all.map(cancelIntS13(a, k1, exitFirst)).find((m) => m !== null);
  if (msg) return fail(msg);
  if (!k1 || exitFirst || all.length) return null;
  return stoppedInK1(a, k1, end) ? null
    : fail('first cancel turn did not interrupt the root');
};

// The attempt stopped in K1's work: a freeze there, or a stopping end
// while the work is still open at the cut.
const stoppedInK1 = (a, k1, end) => frozenIn(a, k1.start, k1.end)
  || (k1.end > a.cut && stopsAt(end));

// Whether the attempt's freeze lies in [from, until).
const frozenIn = (a, from, until) => a.freeze !== null
  && a.freeze >= from && a.freeze < until;
const outsideK1 = (k1, x) => !k1 || x.pos < k1.start || x.pos >= k1.end;

// Part 1's verdict on the k-th cancel interrupt within the cut.
const cancelIntS13 = (a, k1, exitFirst) => (x, k) => {
  if (!x.root) return S13_MSG.notRoot;
  if (outsideK1(k1, x)) return S13_MSG.outside;
  if (frozenIn(a, k1.start, x.pos)) return S13_MSG.stopped;
  if (exitFirst) return S13_MSG.ended;
  return k > 0 ? S13_MSG.twice : null;
};

// Part 2: no event within the cut names a later cancel's turn, other than
// its sample issue (namedRef leaves those out).
const part2S13 = (a, turns) => {
  const namedInCut = (r) => has(a.named, r.idx) && a.named[r.idx] <= a.cut;
  return turns.slice(1).some(namedInCut) ? fail(LATER_MSG) : null;
};

// Part 3: a later cancel's work holds only events handler code does not
// cause.
const part3S13 = (turns) => {
  const loud = (r) => r.work !== null && r.loud !== null
    && r.loud < r.work.end;
  return turns.slice(1).some(loud) ? fail(LATER_MSG) : null;
};

// Calls issued after the first cancel signal was consumed are sends.
const sendsS13 = (a, journal, P) => {
  const isCancel = ([idx]) =>
    journal.find((x) => x.idx === Number(idx))?.e === 'cancel';
  const from = Math.min(...Object.entries(a.cons13).filter(isCancel)
    .map(([, pos]) => pos));
  const plainCall = (i) => {
    const cmd = journalCmd(journal, i.idx);
    return i.pos > from && cmd?.c === 'call'
      && own(P.ops, cmd.op)?.s === 'call';
  };
  return a.iss13.some(plainCall) ? fail(S13_ABSORBED.plainCall) : null;
};

const S13_MSG = {
  notRoot: 'cancellation interrupted a fiber other than the root',
  outside: 'cancellation interrupt outside the first cancel turn',
  stopped: 'cancellation interrupt after a stop in the first cancel turn',
  ended: "cancellation interrupt after the root's body ended",
  twice: 'root interrupted by cancellation twice',
};

// The turn an event names, other than a sample's issue (part 2).
const TURN_NAMED = new Set(['deliver', 'interrupt', 'release']);
const namedRef = (e) => {
  if (e.t === 'issue') return e.cause?.by === 'sample' ? null : e.cause?.turn;
  return TURN_NAMED.has(e.t) ? e.turn : null;
};

// Part 3: what the work of the turn for entry `idx` may hold, were it a
// later cancel's.
const inertS13 = (idx, e) => S13_INERT.has(e.t)
  || (e.t === 'abort' && e.cause === 'ended')
  || (e.t === 'violation' && e.kind === 'overflow')
  || (e.t === 'sdkIssue' && e.signalIdx !== idx);

// Calls after a cancel are sends; after the root's exit nothing is taken.
const S13_ABSORBED = {
  plainCall: 'call issued after a cancel signal was consumed is not a send',
  turn: 'turn after the root exited',
  sample: 'sample after the root exited',
  interrupt: 'cancellation interrupt after the root exited',
};

// What an event after the root's exit would take, if anything (part 4).
const absorbedKind = (e) => {
  if (e.t === 'turn' && e.cause === 'journal') return 'turn';
  if (e.t === 'sample') return 'sample';
  return e.t === 'interrupt' && e.cause === 'cancel' ? 'interrupt' : null;
};

// Each SDK cancel must target a call, and every sdkIssue of the attempt must
// name the journal's first cancel entry, the only signal that may make the
// SDK cancel anything.
const notACall = (journal) => (e) => e.e === 'cmd'
  && e.cmd.c === 'cancelCall' && e.cmd.by === 'sdk'
  && journalCmd(journal, e.cmd.target)?.c !== 'call';

const sdkPartS13 = (journal) => {
  const bad = journal.find(notACall(journal));
  return bad ? fail('SDK cancelled something that is not a call', bad) : null;
};

const onlyFirstSignal = (a, journal) => {
  const first = journal.find((e) => e.e === 'cancel')?.idx;
  const later = a.sdkSignals.find((idx) => idx !== first);
  return later === undefined ? null
    : fail('a later cancel signal made the SDK cancel a call', { later });
};

// =====================================================================
// S14a: after the root's cancel interrupt and before its exit, no refused
// start, and every command issued then is journaled (output or suspension).
// Kept: whether the root was interrupted by cancellation and the indices of
// the commands issued in that window.

const S14a = {
  mut: { issue: ['window'] },
  fresh: () => ({ cancelled: false, window: [] }),
  event: (a, e, P) => {
    if (e.t === 'interrupt' && e.fiber === P.root && e.cause === 'cancel') a.cancelled = true;
    const open = a.cancelled && a.rootExit === null;
    if (open && e.t === 'violation' && e.kind === 'refusedAtClosing' && a.viol === e.pos) {
      hit(a, fail('finalizer start refused while the attempt was open'));
    }
    if (open && e.t === 'issue' && !(e.t === 'interrupt')) a.window.push(e.cmdIdx);
  },
  end: (a, item) => {
    if (!['output', 'suspended'].includes(a.endKind)) return null;
    const lost = a.window.find((idx) => !journalCmd(item.journalOut, idx));
    return lost !== undefined ? fail('finalizer command not journaled', { idx: lost }) : null;
  },
};

// =====================================================================
// S14b: calls after a consumed cancel are sends keyed <invocation id>:<n>.
// Kept across attempts: every send's key with its index, and the ids seen.

const sendChecks = (journal) => {
  let n = 0;
  return journal.filter((e) => e.e === 'cmd').map((e) => {
    const me = e.cmd.c === 'send' ? { idx: e.idx, key: e.cmd.key, n } : null;
    if (['run', 'sleep', 'call', 'send', 'attach'].includes(e.cmd.c)) n += 1;
    return me;
  }).filter(Boolean);
};

const keyOk = (s) => {
  const cut = typeof s.key === 'string' ? s.key.lastIndexOf(':') : -1;
  return cut >= 1 && s.key.slice(cut + 1) === String(s.n);
};

const CALL_NOT_SEND =
  'call issued after a cancel signal was consumed is not a send';

// Whether a consumed entry is a cancel, and whether an issue is a call,
// is journalOut's to say, as the predicate reads them (review
// mxv0g2vn-axsiar, R17: the trace's copy may differ); so the consumes and
// issues are kept by journal index and position (R15) to the end.
const S14b = {
  x0: () => ({ keys: {}, ids: [] }),
  fresh: () => ({ cons14b: [], iss14b: [] }),
  event: (a, e) => {
    const at = { idx: e.cmdIdx ?? e.entryIdx, pos: e.pos };
    if (e.t === 'consume') a.cons14b = [...a.cons14b, at];
    if (e.t === 'issue') a.iss14b = [...a.iss14b, at];
  },
  end: (a, item, P, x) => callAfterCancel(a, item.journalOut, P)
    ?? sendKeysS14b(item, x),
  final: (x, item) => {
    const bad = (item.children ?? []).find(childKeyDiffers(x));
    return bad ? fail('child key differs from its send', bad) : null;
  },
};

// A call issued after the first consume of a cancel entry.
const callAfterCancel = (a, journal, P) => {
  const entryAt = (idx) => journal.find((x) => x.idx === idx);
  const cancels = a.cons14b.filter((c) => entryAt(c.idx)?.e === 'cancel');
  const from = Math.min(...cancels.map((c) => c.pos));
  const isCall = (i) => {
    const cmd = journalCmd(journal, i.idx);
    return cmd?.c === 'call' && own(P.ops, cmd.op)?.s === 'call';
  };
  const bad = a.iss14b.find((i) => i.pos > from && isCall(i));
  return bad ? fail(CALL_NOT_SEND) : null;
};

// The sends' keys: well formed, one per send, one invocation id.
const sendKeysS14b = (item, x) => {
  const sends = sendChecks(item.journalOut);
  const bad = sends.find((s) => !keyOk(s));
  if (bad) return fail('send key is not <invocation id>:<n>', bad);
  const shared = sends.find(keySeenS14b(x));
  if (shared) return fail('two sends share a key', shared);
  return x.ids.length > 1 ? fail('send keys name different invocation ids')
    : null;
};

// Notes send `s`'s key and invocation id across attempts; true if another
// send already has its key, which stops the notes there.
const keySeenS14b = (x) => (s) => {
  if (has(x.keys, s.key) && x.keys[s.key] !== s.idx) return true;
  setAt(x.keys, s.key, s.idx);
  const id = s.key.slice(0, s.key.lastIndexOf(':'));
  if (!x.ids.includes(id)) x.ids.push(id);
  return false;
};
const childKeyDiffers = (x) => (c) => c.kind === 'send'
  && Object.entries(x.keys).some(([k, idx]) => idx === c.viaCmd
    && k !== c.key);

// =====================================================================
// S14d: a compensation's outcome reaches its finalizer; the child is never
// cancelled. Kept: whether the root was cancelled, each compensation send
// (index, key, owner, whether its owner was interrupted since, the attach
// result's value and whether it was delivered), and across attempts the
// compensation indices, the cancel targets and whether any attempt was killed.

// K1, for the compensations (HISTORY.md, Terms): the first turn whose cause
// is a consumed cancel entry; sends issued from its work on are
// compensations, by any fiber. Kept: the consumed cancel entries, whether
// the open turn is K1 and whether K1's work has begun.
const K1_FRESH = () => ({ cancelIdx: [], k1Seen: false, inK1: false,
  k1Started: false });
const trackK1 = (a, e) => {
  if (e.t === 'consume' && e.entry?.e === 'cancel') {
    a.cancelIdx = addTo(a.cancelIdx, e.entryIdx);
  }
  if (e.t === 'turn') {
    a.inK1 = !a.k1Seen && e.cause === 'journal'
      && a.cancelIdx.includes(e.entryIdx);
    if (a.inK1) a.k1Seen = true;
  }
  if (e.t === 'sample' && a.inK1) a.k1Started = true;
};

// S14(d)'s four clauses (approved design §2.1), judged at the attempt's
// end from what the monitor kept (see S14dOf). Every fact read there is
// counted only if it came within the cut, as the predicate reads only
// that far (F4).
const LOST_MSG = 'finalizer did not receive the child outcome';

const attachedTwice = (journal, c) => journal.filter((e) => e.e === 'cmd'
  && e.cmd.c === 'attach' && e.cmd.target === c?.key).length > 1;

// First positions, replaced rather than written in place.
const firstIn = (table, k, v) => (has(table, k) ? table
  : { ...table, [k]: v });

const trackS14d = (a, e) => {
  if (e.t === 'issue') {
    const was = own(a.iss14, e.cmdIdx);
    a.iss14 = { ...a.iss14, [e.cmdIdx]: { pos: was?.pos ?? e.pos,
      fiber: was ? was.fiber : e.fiber, last: e.pos } };
  }
  if (e.t === 'consume') a.cons14 = firstIn(a.cons14, e.entryIdx, e.pos);
  if (e.t === 'sample') a.app14 = firstIn(a.app14, e.cmdIdx, e.pos);
  if (e.t === 'release') {
    a.rel14 = [...a.rel14,
      { fiber: e.fiber, op: e.op, turn: e.turn, pos: e.pos }];
  }
  if (e.t === 'deliver' && typeof e.turn === 'number') {
    a.dels14 = [...a.dels14, { turn: e.turn, fiber: e.fiber, op: e.op,
      value: e.value, pos: e.pos }];
  }
};

const setLast14 = (a, patch) => {
  a.t14 = [...a.t14.slice(0, -1), { ...a.t14.at(-1), ...patch }];
};

// Each journal turn, with whether its entry was consumed before it, and
// its work: from its first sample to the next consume or turn, with the
// first delivery in it.
// The open work closes at a consume or turn; else its first delivery.
const inWork14 = (a, e, r) => {
  if (WORK_ENDS.has(e.t)) setLast14(a, { we: e.pos });
  else if (e.t === 'deliver' && r.del === null) setLast14(a, { del: e.pos });
};

const openRecord14 = (a, e) => {
  if (e.cause !== 'journal') return;
  a.t14 = [...a.t14, { pos: e.pos, idx: e.entryIdx,
    consumed: has(a.cons14, e.entryIdx), ws: null, we: null, del: null }];
};

const workS14d = (a, e) => {
  const r = a.t14.at(-1);
  if (r && r.ws !== null && r.we === null) inWork14(a, e, r);
  if (e.t === 'sample' && firstSampleOf(a, r)) setLast14(a, { ws: e.pos });
  if (e.t === 'turn') openRecord14(a, e);
};

// The compensations: sends, as journalOut has them, issued from K1's
// work on, K1 being the first journal turn whose entry, consumed before
// it, journalOut makes a cancel.
const compsS14d = (a, journal) => {
  const k1 = a.t14.find((t) => t.consumed
    && journal.find((x) => x.idx === t.idx)?.e === 'cancel');
  const from = k1?.ws ?? Infinity;
  const isComp = (i) => journalCmd(journal, i)?.c === 'send'
    && a.iss14[i].last >= from;
  return Object.keys(a.iss14).map(Number).filter(isComp);
};

// Compensation `idx` with its op, owner, and its attach's result R (as
// journalOut has them), if the race consumed R within the cut; else null.
const resultS14d = (a, journal) => (idx) => {
  const send = journalCmd(journal, idx);
  const attach = journal.find((e) => e.e === 'cmd' && e.cmd.c === 'attach'
    && e.cmd.target === send.key);
  const R = attach && journal.find((e) => e.e === 'notif'
    && e.of === attach.idx && !isId(e.value));
  const q = R && has(a.cons14, R.idx) ? a.cons14[R.idx] : Infinity;
  return q <= a.cut ? { op: send.op, owner: a.iss14[idx].fiber, R, q }
    : null;
};

// The attempt's verdict, with the parts in `off` removed (twice, lost).
const endS14d = (off) => (a, item, P, x) => {
  const journal = item.journalOut;
  x.targets.push(...journal.filter((e) => e.e === 'cmd'
    && e.cmd.c === 'cancelCall').map((e) => e.cmd.target));
  if (a.endKind === 'killed') x.killed = true;
  const comps = compsS14d(a, journal);
  x.comps.push(...comps);
  const twice = !off.has('twice') && comps.some((idx) =>
    attachedTwice(journal, journalCmd(journal, idx)));
  if (twice) return fail('compensation attached twice');
  const lost = !off.has('lost') && comps.map(resultS14d(a, journal))
    .find((c) => c !== null && !reachedEnd(a, c, item, P));
  return lost ? fail(LOST_MSG, { R: lost.R.idx }) : null;
};

// S14(d) with the parts in `off` removed. Which sends are compensations
// (K1 is the first journal turn whose consumed entry journalOut makes a
// cancel), which attach is a send's and which entry is the attach's
// result R are journalOut's to say, as S14(d)'s predicate reads them, and
// the trace may show R's delivery, a release or a turn before R is known
// (R15; de-21). So the monitor keeps, by journal index or position, what
// the end needs to judge each compensation: each command's first issue
// (position and fiber) and last issue position, each entry's first
// consume, each journal turn with its work (start, end and first
// delivery), the releases, the deliveries that name a turn, and each
// sample's first apply.
const S14dOf = (off) => ({
  x0: () => ({ comps: [], targets: [], killed: false }),
  fresh: () => ({ iss14: {}, cons14: {}, t14: [], rel14: [], dels14: [],
    app14: {} }),
  event: (a, e) => {
    trackS14d(a, e);
    workS14d(a, e);
  },
  end: endS14d(off),
  final: (x, item) => {
    const bad = x.comps.find((idx) => {
      const child = (item.children ?? []).find((c) => c.viaCmd === idx);
      return x.targets.includes(idx) || child?.cancelled
        || (child?.killed && !x.killed);
    });
    return bad !== undefined
      ? fail('compensation child cancelled', { send: bad }) : null;
  },
});

const CUT_ENDS = ['crashed', 'killed', 'ended', 'retry', 'suspended'];

// The facts within the cut that the clauses read: R's turn, journal turns
// above R begun after R's consume and before `until`, and F's releases
// of o.
const turnForR = (a, c) => a.t14.find((t) => t.idx === c.R.idx
  && t.pos <= a.cut) ?? null;
const turnsAbove = (a, c, until) => a.t14.some((t) => t.idx > c.R.idx
  && t.pos > c.q && t.pos < until && t.pos <= a.cut);
const releasesOf14 = (a, c) => a.rel14.filter((r) => r.pos <= a.cut
  && r.fiber === c.owner && r.op === c.op);

// Clause 1: R delivered in its turn, to F, as o, with R's value.
const deliveredR = (a, c) => a.dels14.some((d) => d.pos <= a.cut
  && d.turn === c.R.idx && d.fiber === c.owner && d.op === c.op
  && same(d.value, c.R.value));

// Clause 2: no turn for R, and F released o before the root's exit,
// naming a turn below R or before R reached the queue.
const releasedFirst = (a, c, exit) => !turnForR(a, c)
  && releasesOf14(a, c).some((r) => r.pos < exit
    && ((typeof r.turn === 'number' && r.turn < c.R.idx) || r.pos < c.q));

// Clause 3: F is a daemon, R was still queued at the root's exit, and
// closing released o.
const queuedAtExit = (a, c, P, exit) => own(P.daemon, c.owner) === true
  && !turnForR(a, c) && !turnsAbove(a, c, exit)
  && releasesOf14(a, c).some((r) => r.pos > exit);

// A sample issued within the cut and not applied within it.
const samplePending = (a, journal) => Object.keys(a.iss14).map(Number)
  .some((i) => journalCmd(journal, i)?.op === 'sample'
    && a.iss14[i].pos <= a.cut && !(has(a.app14, i) && a.app14[i] <= a.cut));

// Clause 4's reasons R was not delivered (ruling 10 for a missing turn):
// R's turn had no work, or its work, cut at end.at, held no delivery and
// the attempt stopped there.
const undeliveredR = (a, c, item) => {
  if (item.end.kind === 'suspended') {
    return samplePending(a, item.journalOut);
  }
  const t = turnForR(a, c);
  if (!t || t.ws === null) return true;
  const end = Math.min(t.we ?? a.pos, a.cut + 1);
  const quiet = !(t.del !== null && t.del < end);
  return quiet && (frozenIn(a, t.ws, end)
    || (end > a.cut && stopsAt(item.end)));
};

// Clause 4: the attempt ends with no root exit, cut before R could be
// delivered (R consumed in the freeze, or not yet delivered).
const cutBeforeR = (a, c, item) => a.rootExit === null
  && CUT_ENDS.includes(item.end.kind) && !turnsAbove(a, c, Infinity)
  && (c.q > (a.freeze ?? Infinity) || undeliveredR(a, c, item));

// Clause 1, delivered; clauses 2 and 3, released; clause 4, cut before
// delivery.
const reachedEnd = (a, c, item, P) => {
  const exit = a.rootExit ?? Infinity;
  return deliveredR(a, c) || releasedFirst(a, c, exit)
    || queuedAtExit(a, c, P, exit) || cutBeforeR(a, c, item);
};

// =====================================================================
// S15: the cancels §1.3 owes, compared exactly with the executor's cancels
// (HISTORY.md, "What the executor owes"). A call or send that is not a
// compensation, released by its owner and not completed, owes one cancel
// once its id is recorded (consumed outside the freeze), in an exact
// window (F2): released before its id, as the next event after the id's
// consume but `done`s; released after it, within the release's work (to
// the next consume or turn).
//
// Which command each issue is, and which consumed entry is an id or a
// result and of what, is journalOut's to say, as the predicate reads them:
// an issue's own `cmd` may differ from the journal (review
// mxv0g2vn-axsiar F4, F6), and journalOut comes only at the attempt's
// end. So the monitor keeps the facts and judges them there (R15 allows
// the positions, judged against journalOut and the cut). Kept: each issue
// by journal index and position, with whether K1's work had begun; the
// first consume of each entry, with the next event but `done`s after it;
// each operation's first release by its owner, with the consume or turn
// that closes its work; each operation's last delivery; and the turns of
// 409 deliveries and of cancel interrupts.
const NOT_CANCELLED = "interrupted fiber's call not cancelled";
const CONFLICT = "a child's 409 became a cancellation";
const REACHED = "a cancelled call's result reached a fiber";
const UNOWED = {
  nonCall: 'executor cancelled a non-call',
  comp: 'executor cancelled a compensation',
  done: 'executor cancelled a completed call',
  other: 'executor cancelled a call of a fiber it did not interrupt',
};

// A table with own entry `k` set to `v`, as a new table.
const withEntry = (table, k, v) => {
  const out = { ...table };
  setAt(out, k, v);
  return out;
};

// The consumes still waiting for the next event but `done`s, and the
// releases whose work is still open, filled by event `e`.
const isWorkEnd = (e) => e.t === 'consume' || e.t === 'turn';
const fillS15 = (a, e) => {
  const fillNext = (c) => (c.next === null
    ? { ...c, next: { pos: e.pos, t: e.t } } : c);
  if (e.t !== 'done') a.cons15 = a.cons15.map(fillNext);
  if (!isWorkEnd(e)) return;
  const close = ([op, r]) => [op, r.until === null ? { ...r, until: e.pos }
    : r];
  a.rel15 = Object.fromEntries(Object.entries(a.rel15).map(close));
};

const keepConsumeS15 = (a, e) => {
  if (a.cons15.some((c) => c.idx === e.entryIdx)) return;
  a.cons15 = [...a.cons15, { idx: e.entryIdx, pos: e.pos, next: null }];
};
const keepReleaseS15 = (a, e, P) => {
  if (own(P.ops, e.op)?.fiber !== e.fiber || has(a.rel15, e.op)) return;
  a.rel15 = withEntry(a.rel15, e.op, { pos: e.pos, until: null });
};
const keepDeliverS15 = (a, e) => {
  a.del15 = withEntry(a.del15, e.op, e.pos);
  if (e.value?.terminal === '409' && e.turn !== undefined) {
    a.d409 = firstAt(a.d409, e.turn, e.pos);
  }
};
// A table of first positions, by turn, replaced rather than written in
// place; kept to judge the 409 clause against the cut (R15).
const firstAt = (table, k, pos) => (has(table, k) ? table
  : withEntry(table, k, pos));
const S15_KEEP = {
  issue: (a, e) => {
    a.iss15 = [...a.iss15, { idx: e.cmdIdx, pos: e.pos, k1: a.k1Started }];
  },
  consume: keepConsumeS15, release: keepReleaseS15, deliver: keepDeliverS15,
  interrupt: (a, e) => {
    if (e.cause === 'cancel' && e.turn !== undefined) {
      a.cInt = firstAt(a.cInt, e.turn, e.pos);
    }
  },
};


// The attempt as journalOut gives it: each issue's command, each consume's
// entry, the compensations (sends issued from K1's work on) and the
// obligations of the calls and sends issued.
const factsS15 = (a, item) => {
  const journal = item.journalOut;
  const entryAt = (idx) => journal.find((x) => x.idx === idx) ?? null;
  const iss = a.iss15.map((i) => ({ ...i, cmd: journalCmd(journal, i.idx) }));
  const F = { a, journal, iss, cut: a.cut, len: a.pos,
    freeze: a.freeze ?? Infinity, stops: stopsAt(item.end),
    output: item.end.kind === 'output',
    cons: a.cons15.map((c) => ({ ...c, entry: entryAt(c.idx) })),
    comps: iss.filter((i) => i.cmd?.c === 'send' && i.k1).map((i) => i.idx) };
  return { ...F, obs: callsS15(F).map(obligationS15(F)).filter(Boolean) };
};

const isCancelIss = (i) => !!i.cmd && isExecutorCancelCmd(i.cmd);
const isCallIss = (i) => CALLS.has(i.cmd?.c);

// Each call or send issued, once, in issue order.
const callsS15 = (F) => F.iss.filter((i, k, all) => isCallIss(i)
  && all.findIndex((x) => x.idx === i.idx) === k);

// Where the race consumed the journal's first id of `idx` ("Recorded").
const recordingS15 = (F, idx) => {
  const k = firstIdIn(F.journal, idx);
  return F.cons.find((c) => c.idx === k)?.pos ?? Infinity;
};

// Whether call or send `i` completed before `pos`: the race consumed a
// result of it, or of a send's attach.
const completedS15 = (F, i, pos) => {
  const of = i.cmd.c === 'call' ? [i.idx] : F.journal.filter((e) =>
    e.e === 'cmd' && e.cmd.c === 'attach' && e.cmd.target === i.cmd.key)
    .map((e) => e.idx);
  return F.cons.some((c) => c.pos < pos && c.entry?.e === 'notif'
    && of.includes(c.entry.of) && !isId(c.entry.value));
};

// The cancel call or send `i` owes, with its window, or null.
const obligationS15 = (F) => (i) => {
  const r = own(F.a.rel15, i.cmd.op) ?? null;
  const q = recordingS15(F, i.idx);
  if (!r || F.comps.includes(i.idx) || !(q < F.freeze)) return null;
  if (completedS15(F, i, Math.max(r.pos, q))) return null;
  if (r.pos >= q) return { idx: i.idx, from: r.pos, until: r.until ?? F.len };
  return { idx: i.idx, next: F.cons.find((c) => c.pos === q).next };
};

// The cancel that meets an obligation: the id's next event, or the first
// cancel in the release's work.
const metS15 = (F, ob) => {
  const mine = F.iss.filter((i) => isCancelIss(i) && i.cmd.target === ob.idx);
  if (ob.until === undefined) {
    return mine.find((i) => i.pos === ob.next?.pos) ?? null;
  }
  return mine.find((i) => i.pos > ob.from && i.pos < ob.until) ?? null;
};

// Where an unmet obligation fails, or null if a stop excuses it; Infinity
// stands for the attempt's end, which counts unless the attempt stops.
const missedS15 = (F, ob) => {
  if (ob.until === undefined) {
    if (ob.next?.t === 'freeze') return null;
    return ob.next ? ob.next.pos : Infinity;
  }
  if (F.freeze > ob.from && F.freeze < ob.until) return null;
  return ob.until < F.len ? ob.until : Infinity;
};
const countsS15 = (F, pos) => (pos === Infinity ? !F.stops : pos <= F.cut);

const owedS15 = (F) => {
  const missed = (ob) => {
    const at = metS15(F, ob) ? null : missedS15(F, ob);
    return at !== null && countsS15(F, at);
  };
  const ob = F.obs.find(missed);
  return ob ? fail(NOT_CANCELLED, { idx: ob.idx }) : null;
};

// The output rule: every call or non-compensation send issued within the
// cut, released by its owner and not completed within the cut, has its id
// recorded (consumed within the cut, outside the freeze) and its cancel
// issued, within the cut.
const outputS15 = (F) => {
  if (!F.output) return null;
  const owed = (i) => {
    const r = own(F.a.rel15, i.cmd.op);
    if (!(r?.pos <= F.cut) || F.comps.includes(i.idx)) return false;
    if (completedS15(F, i, F.cut + 1)) return false;
    const q = recordingS15(F, i.idx);
    const cancelled = F.iss.some((x) => isCancelIss(x) && x.pos <= F.cut
      && x.cmd.target === i.idx);
    return !(q < F.freeze && q <= F.cut && cancelled);
  };
  const bad = F.iss.filter((i) => i.pos <= F.cut && isCallIss(i)).find(owed);
  return bad ? fail(NOT_CANCELLED, { op: bad.cmd.op }) : null;
};

// Why a cancel meets no obligation in its window.
const unowedS15 = (F, x) => {
  const i = callsS15(F).find((c) => c.idx === x.cmd.target);
  if (!i) return UNOWED.nonCall;
  if (F.comps.includes(i.idx)) return UNOWED.comp;
  return completedS15(F, i, x.pos) ? UNOWED.done : UNOWED.other;
};
const extraS15 = (F) => {
  const met = F.obs.map((ob) => metS15(F, ob)?.pos);
  const x = F.iss.find((i) => isCancelIss(i) && i.pos <= F.cut
    && !met.includes(i.pos));
  return x ? fail(unowedS15(F, x)) : null;
};

// No result of a cancelled call reaches a fiber after its cancel.
const deliveredS15 = (F) => {
  const late = (x) => {
    const op = journalCmd(F.journal, x.cmd.target)?.op;
    return op !== undefined && has(F.a.del15, op) && F.a.del15[op] > x.pos;
  };
  return F.iss.some((x) => isCancelIss(x) && late(x)) ? fail(REACHED) : null;
};

// The 409 clause: no cancel interrupt names a turn that delivered a 409,
// both within the cut.
const conflictS15 = (F) => {
  const within = (table) => (t) => has(table, t) && table[t] <= F.cut;
  const turns = Object.keys(F.a.d409).filter(within(F.a.d409));
  return turns.some(within(F.a.cInt)) ? fail(CONFLICT) : null;
};

// Each part with the id a gate-integrity test removes it by, in the
// predicate's order.
const S15_PARTS = [['owed', owedS15], ['output', outputS15],
  ['extra', extraS15], ['delivered', deliveredS15],
  ['conflict', conflictS15]];

// S15 with the parts in `off` removed (owed, output, extra, delivered,
// conflict, as the predicate names them).
const S15of = (off) => ({
  fresh: () => ({ ...K1_FRESH(), iss15: [], cons15: [], rel15: {},
    del15: {}, d409: {}, cInt: {} }),
  event: (a, e, P) => {
    trackK1(a, e);
    fillS15(a, e);
    own(S15_KEEP, e.t)?.(a, e, P);
  },
  end: (a, item) => {
    const F = factsS15(a, item);
    const parts = S15_PARTS.filter(([id]) => !off.has(id));
    return parts.reduce((found, [, part]) => found ?? part(F), null);
  },
});

// =====================================================================
// S16: run records by how an attempt ends.

const PERSISTED = ['output', 'suspended'];
const valueFits = (eff, v) => {
  if (eff.entered === false) return v?.terminal === ABORTED;
  if (eff.settled === 'ok') return !!v && 'ok' in v;
  if (eff.settled === 'terminal') return !!v && 'terminal' in v && v.terminal !== ABORTED;
  if (eff.settled === 'aborted') return v?.terminal === ABORTED;
  return false;
};

// S16a: in an output attempt every settled or refused run is journaled
// before Output. Kept: nothing from the trace.
const S16a = {
  end: (a, item) => {
    if (item.end.kind !== 'output') return null;
    const out = outputIdx(item.journalOut);
    const bad = item.effects.find((e) => (e.entered === false
      || (e.entered && ['ok', 'terminal', 'aborted'].includes(e.settled)))
      && !(runResult(item.journalOut, e.op)?.idx < out));
    return bad ? fail('settled run not journaled before output', bad) : null;
  },
};

// The runs an attempt owes the next one, and whether the next one paid:
// entered or refused the run, or journaled its terminal abort.
const rerunClaim = (owed) => ({
  x0: () => ({ prev: null }),
  end: (a, item, P, x) => {
    const effects = item.effects;
    const rerun = effects.find((e) => e.entered === true && runResult(a.journalIn, e.op));
    const prev = x.prev;
    x.prev = { n: a.n, owed: owed(item, a) };
    if (owed.rerunCheck && rerun) return fail('run with a journaled result executed again', rerun);
    if (!prev || a.n !== prev.n + 1 || item.end.kind !== 'output') return null;
    const paid = (op) => effects.some((e) => e.op === op && (e.entered === true || e.entered === false))
      || (runResult(item.journalOut, op)?.value?.terminal === ABORTED && !runResult(a.journalIn, op));
    const missing = prev.owed.find((op) => !paid(op));
    return missing ? fail('run whose result was not journaled did not execute again', { op: missing }) : null;
  },
  start: (a, item) => { a.journalIn = item.journalIn; },
});

const unjournaled = (kind) => Object.assign((item) => (item.end.kind === kind
  ? item.effects.filter((e) => e.entered && !runResult(item.journalOut, e.op)).map((e) => e.op) : []),
{ rerunCheck: true });

const S16d = rerunClaim(unjournaled('ended'));
const S16e = rerunClaim(unjournaled('crashed'));

// S16f: no attempt after a kill. Kept: whether an attempt was killed.
const S16f = {
  x0: () => ({ killed: false }),
  start: (a, item, P, x) => { if (x.killed) hit(a, fail('an attempt followed a kill')); },
  end: (a, item, P, x) => { if (item.end.kind === 'killed') x.killed = true; return null; },
};

// S16c: at suspension nothing executes and every settled or refused run
// is journaled with its outcome. Kept: nothing from the trace.
const S16c = {
  end: (a, item) => {
    if (item.end.kind !== 'suspended') return null;
    const bad = item.effects.find((e) => (e.entered && e.settled === null)
      || (e.entered !== null && !valueFits(e, runResult(item.journalOut, e.op)?.value)));
    return bad ? fail('suspension lost or left running a closure', bad) : null;
  },
};

// S16b: the freeze. Kept: the first retryable settle's position, the first
// retryable done (index, position), the closures done but not yet settled,
// the successes and terminal failures settled (index, position), each
// closure's first non-retryable proposal and the first retryable one, and
// across attempts the runs the attempt owes the next.
const S16bRerun = rerunClaim((item) => (item.end.kind === 'retry'
  ? item.effects.filter((e) => e.settled === 'retryable').map((e) => e.op) : []));

const S16b = {
  mut: { done: ['openDone'], settle: ['retryDone', 'settledOk'], propose: ['proposedOk'] },
  x0: S16bRerun.x0,
  start: S16bRerun.start,
  fresh: () => ({ firstRetrySettle: null, retryDone: null, openDone: [], settledOk: [],
    proposedOk: {}, firstRetryPropose: null, anySettle: false }),
  event: (a, e) => {
    quietFrozen(a, e);
    lifeS16b(a, e);
  },
  end: (a, item, P, x) => {
    const f = endS16b(a, item);
    const g = S16bRerun.end(a, item, P, x);
    return f ?? g;
  },
};

// Neither a new turn (of any cause) nor a delivery may come between a done
// of any outcome and its settle. Events of the closure's turn that cross no
// await (rootExit, release, abort) may. A delivery follows its turn's
// applied sample, so one in the gap shows the executor went on past an
// await without settling, even inside the open turn (issue #51). M8: a run's
// Effect "can finish outside a turn and during the freeze"; §7.4: after a
// retryable failure the executor "runs no turn, delivers nothing, issues no
// command". Consume and sample stay allowed in the gap.
const DONE_GAP = new Set(['turn', 'deliver']);
const PREFIX_OK = new Set(['done', 'settle', 'propose', 'wrapper',
  'consume', 'warn', 'sdkIssue']);
const FROZEN_FORBIDS = new Set(['turn', 'deliver', 'issue', 'enter']);

const lifeS16b = (a, e) => {
  if (a.openDone.length && DONE_GAP.has(e.t)) pend(a, e.pos, fail('settlement held past an executor action'));
  if (e.t === 'done') {
    a.openDone.push(e.cmdIdx);
    if (e.outcome === 'retryable' && a.retryDone === null) a.retryDone = { idx: e.cmdIdx, pos: e.pos };
  }
  const s = a.firstRetrySettle;
  if (s !== null && e.pos > s) {
    if (e.t === 'deliver') pend(a, e.pos, fail('delivery after a retryable settle'));
    if (FROZEN_FORBIDS.has(e.t)) pend(a, e.pos, fail('executor acted after a retryable settle'));
    if (a.freeze === null && !PREFIX_OK.has(e.t) && e.t !== 'freeze') pend(a, e.pos, fail('freeze did not start at the retryable settle'));
  }
  if (e.t === 'freeze' && a.firstRetrySettle === null) a.freezeBeforeSettle = e.pos;
  if (e.t === 'settle') settleS16b(a, e);
  if (e.t === 'propose') {
    if (e.outcome === 'retryable') a.firstRetryPropose ??= e.pos;
    else if (!(e.cmdIdx in a.proposedOk)) a.proposedOk[e.cmdIdx] = e.pos;
  }
};

const settleS16b = (a, e) => {
  a.anySettle = true;
  a.openDone = a.openDone.filter((i) => i !== e.cmdIdx);
  if (e.outcome === 'retryable' && a.firstRetrySettle === null) a.firstRetrySettle = e.pos;
  // The first retryable done's settle must not come after another
  // retryable settle.
  if (a.retryDone && e.cmdIdx === a.retryDone.idx && !a.retryDone.settled) {
    a.retryDone.settled = true;
    if (a.firstRetrySettle !== null && a.firstRetrySettle < e.pos) {
      pend(a, Math.max(a.retryDone.pos, a.firstRetrySettle), fail('freeze did not start at the first retryable completion'));
    }
  }
  if (['ok', 'terminal'].includes(e.outcome) && !isSampleOp(e.op)) a.settledOk.push({ idx: e.cmdIdx, pos: e.pos });
};

const endS16b = (a, item) => {
  const s = a.firstRetrySettle !== null && a.firstRetrySettle <= a.cut ? a.firstRetrySettle : null;
  const frozen = a.freeze !== null && a.freeze <= a.cut;
  if (s === null && a.anySettle && frozen) return fail('freeze without a retryable settle before it');
  if (s !== null && a.freeze !== null && a.freeze < s) return fail('freeze before the first retryable settle');
  if (s !== null && !(a.freeze !== null && a.freeze > s && frozen) && !['crashed', 'killed'].includes(a.endKind)) {
    return fail('retryable settle not followed by a freeze before the end');
  }
  if (a.endKind === 'retry' && (a.firstRetryPropose !== null || Object.keys(a.proposedOk).length)) {
    const first = a.firstRetryPropose ?? Infinity;
    const bad = a.settledOk.filter((x) => x.pos <= a.cut).find((x) => !(a.proposedOk[x.idx] < first));
    if (bad) return fail('a settled outcome was not proposed before the retryable failure', bad);
  }
  const failed = item.effects.filter((e) => e.settled === 'retryable');
  if (a.freeze !== null && !failed.length) return fail('freeze with no retryable closure failure');
  return failed.length && PERSISTED.includes(item.end.kind)
    ? fail('attempt with a retryable closure failure was not retried') : null;
};

// =====================================================================
// S17: retained runs reach no fiber and leave the race only consumed.
// Kept: each run's first release (position), each operation's last
// delivery, and the consumed entries' indices with positions, judged
// against journalOut at attemptEnd.

// Which consumed entry is a run's result is journalOut's to say, as S17's
// predicate reads it (review mxv0g2vn-axsiar, R17: a result may be
// consumed before its run is issued), so a run's release is judged
// retained or not at the end.
const S17 = {
  mut: { consume: ['cons'], release: ['relAt'], deliver: ['delLast'] },
  fresh: () => ({ relAt: {}, delLast: {}, cons: {} }),
  event: (a, e, P) => {
    if (e.t === 'consume') a.cons[e.entryIdx] ??= e.pos;
    if (e.t === 'release' && own(P.ops, e.op)?.s === 'run') {
      setFirst(a.relAt, e.op, e.pos);
    }
    if (e.t === 'deliver') setAt(a.delLast, e.op, e.pos);
  },
  end: (a, item) => endS17(a, item),
};

const consList = (cons) => Object.entries(cons)
  .map(([idx, pos]) => ({ idx: Number(idx), pos }));

// Retained run `op`'s failure: delivered after its release; its result
// passed over by the race within the cut; or, at an output end, not
// consumed within the cut before Output.
const retainedS17 = (a, item) => (op) => {
  if (has(a.delLast, op) && a.delLast[op] > a.relAt[op]) {
    return 'retained run delivered to a fiber';
  }
  return leftOpenS17(a, item, op)
    ? 'retained run left the race unconsumed or output came first' : null;
};
const leftOpenS17 = (a, item, op) => {
  const output = item.end.kind === 'output';
  const n = runResult(item.journalOut, op);
  if (!n) return output;
  const consumedOk = has(a.cons, n.idx) && a.cons[n.idx] <= a.cut;
  const passed = consList(a.cons).some((c) => c.idx > n.idx
    && c.pos <= a.cut);
  const early = output
    && !(n.idx < outputIdx(item.journalOut) && consumedOk);
  return (passed && !consumedOk) || early;
};

const endS17 = (a, item) => {
  const cons = consumedIn(consList(a.cons), item.journalOut);
  const retained = Object.keys(a.relAt)
    .filter((op) => !(resultPosIn(cons, op) < a.relAt[op]));
  const msg = retained.map(retainedS17(a, item)).find(Boolean);
  return msg ? fail(msg) : null;
};

// =====================================================================
// S18: aborts only for their causes; failures classified by the record.
// Which consumed entry is a run's result or a deadline's completion, and
// which run a deadline sleep belongs to, is journalOut's to say, as S18's
// predicate reads it (R15; de-21: a run's issue in the trace may be
// missing or late). So the monitor keeps, until the attempt's end, the
// consumes, each command's first issue, the interrupts, each operation's
// first release and the aborts, each with its position, and judges there.

const S18 = {
  mut: { release: ['rel'], issue: ['iss18'] },
  fresh: () => ({ rel: {}, iss18: {}, cons18: [], ints: [], aborts: [] }),
  event: (a, e) => {
    if (e.t === 'issue') setFirst(a.iss18, e.cmdIdx, e.pos);
    if (e.t === 'interrupt') {
      a.ints = [...a.ints, { fiber: e.fiber, pos: e.pos }];
    }
    if (e.t === 'release') setFirst(a.rel, e.op, e.pos);
    if (e.t === 'consume') {
      a.cons18 = [...a.cons18, { idx: e.entryIdx, pos: e.pos }];
    }
    if (e.t === 'abort') {
      a.aborts = [...a.aborts, { op: e.op, cause: e.cause, pos: e.pos }];
    }
  },
  end: (a, item, P) => {
    const f = factsS18(a, item.journalOut, P);
    return abortsS18(a, P, f) ?? dueS18(a, P, f) ?? classifiedS18(a, item);
  },
};

// What the end reads of journalOut: where each run's result and deadline
// completion were first consumed, where it was first issued, and the
// deadline pairing.
const factsS18 = (a, journal, P) => {
  const cons = consumedIn(a.cons18, journal);
  const pairs = pairFromJournal(journal, P);
  const runIdx = (op) => journal.filter((e) => e.e === 'cmd'
    && e.cmd.c === 'run' && e.cmd.op === op).map((e) => e.idx);
  const issuedAt = (op) => Math.min(...runIdx(op)
    .filter((idx) => has(a.iss18, idx)).map((idx) => a.iss18[idx]));
  return { pairs, issuedAt, resultAt: (op) => resultPosIn(cons, op),
    deadlineAt: (op) => deadlinePosIn(cons, pairs, op) };
};

// The first abort without its cause.
const abortsS18 = (a, P, f) => {
  const why = a.aborts.map(abortWhy(a, P, f)).find((w) => w !== null);
  return why ? fail(why) : null;
};

const abortWhy = (a, P, f) => (ab) => {
  const st = own(P.ops, ab.op);
  if (st?.s !== 'run') return 'abort of something not a run';
  if (ab.cause === 'ended') {
    return a.endKind === 'ended' && ab.pos > a.cut ? null
      : 'ended abort without an Ended cut';
  }
  if (ab.cause === 'deadline') {
    const q = f.deadlineAt(ab.op);
    return q <= ab.pos && !(f.resultAt(ab.op) < q) ? null
      : 'deadline abort without its cause';
  }
  return interruptJustified(a, st, f, ab) ? null
    : 'interrupt abort without an interrupt';
};

// An interrupt abort: the run was released, or its owner interrupted after
// its issue, by the abort, and its result was not consumed before it.
const interruptJustified = (a, st, f, ab) => {
  const issued = f.issuedAt(ab.op);
  const released = has(a.rel, ab.op) && a.rel[ab.op] <= ab.pos;
  const hitOwner = (x) => x.fiber === st.fiber && x.pos > issued
    && x.pos <= ab.pos;
  return (released || a.ints.some(hitOwner))
    && !(f.resultAt(ab.op) < ab.pos);
};

// A run released within the cut before its result was consumed, or one
// whose deadline completion was consumed within the cut before its result,
// that was never aborted.
const dueS18 = (a, P, f) => {
  const aborted = (op) => a.aborts.some((x) => x.op === op);
  const releasedDue = ([op, r]) => own(P.ops, op)?.s === 'run'
    && !(f.resultAt(op) < r) && r <= a.cut && !aborted(op);
  if (Object.entries(a.rel).some(releasedDue)) {
    return fail('interrupted fiber\'s run not aborted');
  }
  const deadlineDue = (op) => {
    const q = f.deadlineAt(op);
    return q <= a.cut && !(f.resultAt(op) < q) && !aborted(op);
  };
  return f.pairs.map(([, op]) => op).some(deadlineDue)
    ? fail('run past its consumed deadline not aborted') : null;
};

// A closure execution whose run's new result in the journal goes against
// what the executor recorded: a terminal abort with no abort recorded, or
// a value that does not fit how it settled.
// An execution the record judges: refused, or entered and settled.
const judgedEff = (eff) => eff.entered !== null
  && !(eff.entered && eff.settled === null);

const misclassified = (a, item) => (eff) => {
  const n = runResult(item.journalOut, eff.op);
  const fresh = n && !runResult(item.journalIn ?? a.journalIn ?? [], eff.op);
  if (!fresh || !judgedEff(eff)) return false;
  const recorded = a.aborts.some((x) => x.op === eff.op);
  return (n.value?.terminal === ABORTED && !recorded)
    || !valueFits(eff, n.value);
};

const classifiedS18 = (a, item) => {
  const bad = item.effects.find(misclassified(a, item));
  return bad ? fail('failure classified against the record', bad) : null;
};
S18.start = (a, item) => { a.journalIn = item.journalIn; };

// =====================================================================
// S19: a deadline sleep's length is its run's deadline; a deadline abort
// follows its completion's consumption, before the run's result. Which run
// a deadline sleep belongs to, and which consumed entry is its completion
// or the run's result, is journalOut's to say (R15; de-21), so the monitor
// keeps the consumes and the deadline aborts, with their positions, and
// judges at the attempt's end.

const DEADLINE_LENGTH =
  'deadline sleep length differs from the run\'s deadline';

const S19 = {
  fresh: () => ({ cons19: [], dl19: [] }),
  event: (a, e) => {
    if (e.t === 'consume') {
      a.cons19 = [...a.cons19, { idx: e.entryIdx, pos: e.pos }];
    }
    if (e.t === 'abort' && e.cause === 'deadline') {
      a.dl19 = [...a.dl19, { op: e.op, pos: e.pos }];
    }
  },
  end: (a, item, P) => {
    const journal = item.journalOut;
    const pairs = pairFromJournal(journal, P);
    const differs = ([idx, op]) =>
      journalCmd(journal, idx)?.ms !== own(P.ops, op)?.deadline;
    if (pairs.some(differs)) return fail(DEADLINE_LENGTH);
    return deadlineAbortsS19(a, consumedIn(a.cons19, journal), pairs);
  },
};

// Each deadline abort comes after its completion was consumed and before
// the run's result was.
const deadlineAbortsS19 = (a, cons, pairs) => {
  const why = (ab) => {
    const q = deadlinePosIn(cons, pairs, ab.op);
    if (!(q <= ab.pos)) {
      return 'deadline abort before its completion was consumed';
    }
    return resultPosIn(cons, ab.op) < q
      ? 'deadline abort after the run\'s result was consumed' : null;
  };
  const msg = a.dl19.map(why).find((m) => m !== null);
  return msg ? fail(msg) : null;
};

// =====================================================================
// S20: the entry gate, samples never held, entry by the signal, re-abort.
// Kept: the entries consumed (a sorted set), the entries consumed before
// the last closure entry (watched: a later turn naming one came too late)
// and before the last such entry made before the root's exit (a cancel
// among them must be named by a turn; journalOut says which are cancels,
// R15), the entries of finished journal turns that applied no sample, the
// open turn's state (its entry, sample applied, action seen, an entry made
// after its sample and before any action), each sample wrapper (command,
// wrapper and enter positions, whether it waited), the aborts recorded,
// and across attempts each journaled abort's run and the indices consumed
// before it.

const S20 = {
  mut: { sample: ['turnState'], deliver: ['turnState'],
    interrupt: ['turnState', 'lastInt'], release: ['rel'],
    abort: ['aborts', 'journaled'], enter: ['turnState'] },
  x0: () => ({ aborts: [] }),
  fresh: () => ({ watched: [], watchedCancels: [], unsampled: [],
    turnState: null, samples: [], aborts: [], journaled: [], consumedIdx: [],
    rel: {}, lastInt: {} }),
  start: (a, item) => { a.journalIn = item.journalIn; },
  event: (a, e, P) => {
    if (e.t === 'consume') consumeS20(a, e);
    if (e.t === 'turn') turnS20(a, e);
    if (a.turnState) progressS20(a, e);
    if (e.t === 'release') setFirst(a.rel, e.op, e.cause);
    if (e.t === 'interrupt') a.lastInt[e.fiber] = e.cause;
    if (e.t === 'abort') abortS20(a, e, P);
    if (LIFE_GATE.has(e.t)) lifeS20(a, e);
  },
  turnEnd: (a, seg) => {
    if (seg.cause === 'journal' && seg.samples.length === 0) {
      a.unsampled = addTo(a.unsampled, seg.entryIdx);
    }
  },
  end: (a, item, P, x) => endS20(a, item, x),
};

const ACTS = new Set(['deliver', 'interrupt']);
const LIFE_GATE = new Set(['wrapper', 'enter']);
const ENTERED_EARLY = 'closure entered before a consumed cause was acted on';

const consumeS20 = (a, e) => {
  a.consumedIdx = addTo(a.consumedIdx, e.entryIdx);
  markWaited(a);
};

// The open journal turn's progress: its sample, then its action.
const progressS20 = (a, e) => {
  if (e.t === 'sample') a.turnState.sampled = true;
  if (ACTS.has(e.t)) actS20(a);
};

// The open turn acted on its cause; a closure entered before that action
// and after its sample entered too early.
const actS20 = (a) => {
  if (a.turnState.enteredBetween !== null) hit(a, fail(ENTERED_EARLY));
  a.turnState.acted = true;
};

// A sample's wrapper opens a record; any enter of its command closes it,
// whatever op the enter names, as the predicate takes the first enter of
// the command after the wrapper (review mxuzcp70-rd6nzt F5: an enter
// renamed to an undeclared op). An enter whose op is no sample's is also a
// closure entry at the gate.
const lifeS20 = (a, e) => {
  const sample = isSampleOp(e.op);
  if (e.t === 'wrapper' && sample) openSampleS20(a, e);
  if (e.t === 'enter') closeSampleS20(a, e);
  if (e.t === 'enter' && !sample) enterS20(a, e);
};

const turnS20 = (a, e) => {
  markWaited(a);
  a.turnState = e.cause === 'journal' ? { idx: e.entryIdx, sampled: false,
    acted: false, enteredBetween: null } : null;
  if (e.cause !== 'journal') return;
  if (a.watched.includes(e.entryIdx)) hit(a, fail(ENTERED_EARLY));
  a.named = addTo(a.named ?? [], e.entryIdx);
};

// A closure entry waits for every journal turn whose cause was consumed
// before it: a finished turn that applied no sample, and the open turn
// until it has sampled and acted, hold it; a later turn naming an entry
// consumed before it comes too late (watched).
const enterS20 = (a, e) => {
  const consumed = (idx) => a.consumedIdx.includes(idx);
  if (a.unsampled.some(consumed)) hit(a, fail(ENTERED_EARLY));
  const t = a.turnState;
  if (t && consumed(t.idx)) openTurnEntry(a, t, e);
  a.watched = a.consumedIdx;
  if (a.rootExit === null) a.watchedCancels = a.consumedIdx;
};

// An entry in the open turn, whose cause was consumed before it: too early
// before the turn's sample; held against its action after it.
const openTurnEntry = (a, t, e) => {
  if (!t.sampled) hit(a, fail(ENTERED_EARLY));
  else if (!t.acted) t.enteredBetween = e.pos;
};

// A consumption or a turn while a sample's wrapper is open marks it as
// having waited.
const markWaited = (a) => {
  const mark = (s) => (s.en === null ? { ...s, waited: true } : s);
  a.samples = a.samples.map(mark);
};

// Each sample wrapper is its own record; an enter closes every open one
// of its command, as the predicate takes the first enter after each.
const openSampleS20 = (a, e) => {
  a.samples = [...a.samples,
    { idx: e.cmdIdx, w: e.pos, en: null, waited: false }];
};
const closeSampleS20 = (a, e) => {
  const close = (s) => (s.idx === e.cmdIdx && s.en === null
    ? { ...s, en: e.pos } : s);
  a.samples = a.samples.map(close);
};

const RELEASED_BY = ['race', 'exit'];
const INTERRUPTED_BY = ['race', 'cancel', 'closing'];

const abortS20 = (a, e, P) => {
  if (!a.aborts.includes(e.op)) a.aborts.push(e.op);
  const owner = own(P.ops, e.op)?.fiber;
  const interrupted = e.cause === 'interrupt'
    && INTERRUPTED_BY.includes(own(a.lastInt, owner));
  const journaled = e.cause === 'deadline'
    || RELEASED_BY.includes(own(a.rel, e.op)) || interrupted;
  if (journaled) {
    a.journaled.push({ op: e.op, pos: e.pos, needs: [...a.consumedIdx] });
  }
};

const endS20 = (a, item, x) => {
  const f = sampleVerdict(a) ?? gateEnd(a, item.journalOut)
    ?? signalVerdict(a, item) ?? refusedVerdict(a, item)
    ?? reAbortVerdict(a, item, x);
  const kept = (j) => ({ op: j.op, needs: j.needs });
  x.aborts.push(...a.journaled.filter((j) => j.pos <= a.cut).map(kept));
  return f;
};

const sampleVerdict = (a) => {
  const bad = a.samples.find((s) => s.w <= a.cut
    && (s.en === null || s.en > a.cut || s.waited));
  return bad ? fail('a sample waited at the gate or was held') : null;
};

// A cancel signal, as journalOut has it, consumed before a closure entry
// made before the root's exit, that no journal turn names.
const gateEnd = (a, journal) => {
  const named = a.named ?? [];
  const waits = (idx) => !named.includes(idx)
    && journal.find((x) => x.idx === idx)?.e === 'cancel';
  return a.watchedCancels.some(waits)
    ? fail('closure entered while a cancel signal waited') : null;
};

const signalVerdict = (a, item) => {
  const bad = item.effects.find((eff) => (eff.entered && eff.signalAbortedAtEntry)
    || (eff.entered === false && (!eff.signalAbortedAtEntry || !a.aborts.includes(eff.op))));
  return bad ? fail('closure entry against its signal', bad) : null;
};

const refusedVerdict = (a, item) => {
  if (!PERSISTED.includes(item.end.kind)) return null;
  const bad = item.effects.find((eff) => eff.entered === false
    && runResult(item.journalOut, eff.op)?.value?.terminal !== ABORTED);
  return bad ? fail('refused run\'s terminal abort not journaled', bad) : null;
};

const reAbortVerdict = (a, item, x) => {
  const inIdx = a.journalIn.map((e) => e.idx);
  const bad = x.aborts.find((ab) => ab.needs.every((i) => inIdx.includes(i)) && !runResult(a.journalIn, ab.op)
    && item.effects.some((e) => e.op === ab.op && e.entered));
  return bad ? fail('closure re-entered although the journal holds its abort', bad) : null;
};

// =====================================================================
// S21: the final outcome by precedence. Kept: whether a violation occurred
// (and its first position), the root's exit outcome and position, whether
// the root's cancel interrupt preceded its exit, and the last attempt's
// end kind with the outcome it requires.

const S21 = {
  x0: () => ({ last: null }),
  fresh: () => ({ exit: null, rootCancelBeforeExit: false }),
  event: (a, e, P) => {
    if (e.t === 'rootExit' && a.exit === null) a.exit = e.outcome;
    if (e.t === 'interrupt' && e.fiber === P.root && e.cause === 'cancel' && a.rootExit === null) a.rootCancelBeforeExit = true;
  },
  end: (a, item, P, x) => {
    const out = item.journalOut.find((e) => e.e === 'output');
    const want = a.viol !== null && a.viol <= a.cut ? 'defect' : !a.exit ? null
      : a.exit.kind === 'defect' ? 'defect' : a.rootCancelBeforeExit ? 'cancelled' : a.exit.kind;
    x.last = { kind: item.end.kind, want: item.end.kind === 'output' ? want : null };
    if (item.end.kind === 'retry') return out ? fail('a retried attempt wrote output') : null;
    if (item.end.kind !== 'output') return null;
    if (!want) return fail('output with no root exit and no violation');
    return out && out.outcome.kind !== want ? fail('output outcome breaks precedence', { want }) : null;
  },
  final: (x, item) => {
    if (x.last?.kind === 'retry') return item.outcome ? fail('retried attempt decided a final outcome') : null;
    return x.last?.kind === 'output' && item.outcome?.kind !== x.last.want
      ? fail('final outcome breaks precedence') : null;
  },
};

// =====================================================================
// S22: what each cut does. Kept: the event count, the aborts recorded and
// the first "ended" abort's position, the issues (index, position) to judge
// against the cut, and across attempts the cancel targets and kills.

const S22 = {
  mut: { abort: ['aborts'], issue: ['iss'] },
  x0: () => ({ targets: [], killed: false }),
  fresh: () => ({ aborts: [], endedAt: null, iss: [] }),
  event: (a, e) => {
    if (e.t === 'abort') {
      if (!a.aborts.includes(e.op)) a.aborts.push(e.op);
      if (e.cause === 'ended') a.endedAt ??= e.pos;
    }
    if (e.t === 'issue') a.iss.push({ pos: e.pos, idx: e.cmdIdx });
  },
  end: (a, item, P, x) => {
    const journal = item.journalOut;
    x.targets.push(...journal.filter((e) => e.e === 'cmd' && e.cmd.c === 'cancelCall').map((e) => e.cmd.target));
    if (item.end.kind === 'killed') x.killed = true;
    if (['crashed', 'killed'].includes(item.end.kind) && a.pos - 1 > a.cut) return fail('events after a crash or kill');
    if (item.end.kind === 'ended' && item.effects.some((e) => e.entered && e.settled === null && !a.aborts.includes(e.op))) {
      return fail('run executing at an Ended cut was not aborted');
    }
    if (a.iss.some((i) => i.pos > a.cut && journal.some((e) => e.idx === i.idx))) {
      return fail('command issued after the cut reached the journal');
    }
    return a.endedAt !== null && !(item.end.kind === 'ended' && a.endedAt > a.cut)
      ? fail('ended abort outside an Ended cut') : null;
  },
  final: (x, item) => {
    const bad = (item.children ?? []).find((c) => (c.cancelled && !x.targets.includes(c.viaCmd))
      || (c.killed && !x.killed));
    return bad ? fail('child cancelled or killed by a cut', bad) : null;
  },
};

// =====================================================================
// S23: exit, closing and finalizers. Kept: each issue by journal index and
// position, with whether K1's work had begun; each operation's first
// delivery and first release; the consumed entries' positions; the
// fibers interrupted for closing after the root's exit; the refused
// start; and the root's cancellation. Which command an issue is, and
// which consumed entry is a result, is journalOut's to say, as the
// predicate reads them (review mxv0g2vn-axsiar F6; R15 allows the
// positions, judged against journalOut and the cut).

const S23 = {
  mut: { issue: ['iss23'], deliver: ['delAt'], consume: ['cons'],
    release: ['relAt'], interrupt: ['closed'] },
  fresh: () => ({ ...K1_FRESH(), closed: [], cons: {}, refusedAt: null,
    rootCancelled: false, iss23: [], delAt: {}, relAt: {} }),
  event: (a, e, P) => {
    // Compensations as HISTORY.md defines them: sends from K1's work on.
    trackK1(a, e);
    const step = own(S23_STEPS, e.t);
    if (step) step(a, e, P);
  },
  end: (a, item, P) => endS23(a, item, P),
};

const CALLS = new Set(['call', 'send']);

const issueS23 = (a, e) => {
  a.iss23.push({ idx: e.cmdIdx, pos: e.pos, k1: a.k1Started,
    closing: e.pos >= closing(a) });
};

const consumeS23 = (a, e) => {
  a.cons[e.entryIdx] ??= e.pos;
};

const interruptS23 = (a, e, P) => {
  const afterExit = a.rootExit !== null && e.pos > a.rootExit;
  if (e.cause === 'closing' && afterExit) a.closed.push(e.fiber);
  const rootCancel = e.fiber === P.root && e.cause === 'cancel';
  if (rootCancel && a.rootExit === null) a.rootCancelled = true;
};

const violationS23 = (a, e) => {
  if (e.kind !== 'refusedAtClosing' || a.refusedAt !== null) return;
  a.refusedAt = e.pos;
  if (a.rootExit === null && a.viol === e.pos) {
    hit(a, fail('start refused before closing'));
  }
};

const S23_STEPS = { issue: issueS23, consume: consumeS23,
  deliver: (a, e) => setFirst(a.delAt, e.op, e.pos),
  release: (a, e) => setFirst(a.relAt, e.op, e.pos),
  interrupt: interruptS23, violation: violationS23 };

// The attempt as journalOut gives it: each issue's command, and where the
// race first consumed a result of each operation.
const factsS23 = (a, journal) => ({ journal,
  iss: a.iss23.map((i) => ({ ...i, cmd: journalCmd(journal, i.idx) })),
  cons: consumedIn(Object.entries(a.cons)
    .map(([idx, pos]) => ({ idx: Number(idx), pos })), journal) });

// Whether `op` was settled before `pos`: delivered, released or its
// result consumed.
const settledBy = (a, F, op, pos) => firstPos(a.delAt, op) < pos
  || firstPos(a.relAt, op) < pos || resultPosIn(F.cons, op) < pos;

// The fibers but the root that still awaited an operation at the root's
// exit.
const liveS23 = (a, F, P) => {
  const ops = F.iss.filter((i) => i.pos < a.rootExit && has(P.ops, i.cmd?.op))
    .map((i) => i.cmd.op).filter((op) => !settledBy(a, F, op, a.rootExit));
  const fibers = ops.map((op) => own(P.ops, op).fiber);
  return [...new Set(fibers)].filter((f) => f !== P.root);
};

// The operations of kind `s` whose first release came before a result
// of theirs was consumed (and after `from`).
const releasedOpen = (a, F, P, s, from = -1) => Object.keys(a.relAt)
  .filter((op) => own(P.ops, op)?.s === s && a.relAt[op] > from
    && !(resultPosIn(F.cons, op) < a.relAt[op]));

const closingIssueS23 = (a, F) => F.iss.find((i) => (i.closing
  || i.pos > a.cut) && i.cmd && !isExecutorCancelCmd(i.cmd));

const endS23 = (a, item, P) => {
  const F = factsS23(a, item.journalOut);
  const bad = closingIssueS23(a, F);
  if (bad) return fail('command issued after closing latched', bad);
  const out = F.journal.find((e) => e.e === 'output');
  const exit = item.end.kind === 'output' && a.rootExit !== null
    ? exitWait(a, item, P, { ...F, outIdx: out?.idx ?? Infinity }) : null;
  return exit ?? outcomeS23(a, out);
};

// The Output's outcome after a refused start, or after the root's
// cancellation.
const outcomeS23 = (a, out) => {
  if (!out) return null;
  if (a.refusedAt !== null && out.outcome.kind !== 'defect') {
    return fail('refused start did not make the outcome a defect');
  }
  // Cancellation constrains a persisted output even before rootExit.
  return a.rootCancelled ? cancelledOutcomeS23(a, out) : null;
};

const cancelledOutcomeS23 = (a, out) => {
  const want = a.viol !== null && a.viol <= a.cut ? 'defect' : 'cancelled';
  return out.outcome.kind === want ? null
    : fail('exit after a cancellation reported the wrong outcome');
};

const consumedBy = (a, idx) => has(a.cons, idx) && a.cons[idx] <= a.cut;

const exitWait = (a, item, P, F) => {
  const left = liveS23(a, F, P).find((f) => !a.closed.includes(f));
  if (left) return fail('live fiber not interrupted at exit', { fiber: left });
  const eff = item.effects.find(unsettledAt(a, F.journal, F.outIdx));
  if (eff) {
    return fail('output before a closure settled or was acknowledged', eff);
  }
  const ret = releasedOpen(a, F, P, 'run').find((op) =>
    !ackedBefore(a, F.journal, op, F.outIdx));
  if (ret) {
    return fail('output before a retained run\'s result was consumed',
      { op: ret });
  }
  const call = releasedOpen(a, F, P, 'call', a.rootExit)
    .find(uncancelledAt(a, F));
  return call ? fail('output before a closing cancel was issued', { op: call })
    : null;
};

// Whether run `op`'s result is journaled before Output and was consumed
// within the cut.
const ackedBefore = (a, journal, op, outIdx) => {
  const n = runResult(journal, op);
  return n?.idx < outIdx && consumedBy(a, n.idx);
};

// A closure still executing, or one settled (not retryably) whose result
// was not acknowledged before Output.
const unsettledAt = (a, journal, outIdx) => (e) =>
  (e.entered && e.settled === null) || (e.settled !== 'retryable'
    && e.entered !== null && !ackedBefore(a, journal, e.op, outIdx));

// An owed call, not a compensation, with no executor cancel journaled
// before Output, or whose journal's id the race did not consume. The
// call is the first issue that journalOut makes a call or send of `op`;
// a compensation, a send issued from K1's work on.
const uncancelledAt = (a, F) => (op) => {
  const iss = F.iss.find((i) => CALLS.has(i.cmd?.c) && i.cmd.op === op);
  if (!iss || F.iss.some((i) => i.cmd?.c === 'send' && i.k1
    && i.idx === iss.idx)) return false;
  const c = F.journal.find((e) => e.e === 'cmd' && e.idx < F.outIdx
    && isExecutorCancelCmd(e.cmd) && e.cmd.target === iss.idx);
  const id = F.journal.find((e) => e.e === 'notif' && e.of === iss.idx
    && isId(e.value));
  return !(c && id && consumedBy(a, id.idx));
};

// =====================================================================
// S25, S26: warnings. Kept: the aborted runs, each consume by journal
// index and position, and each warning's runs and position with the
// aborted runs at its time; judged with the effects and journalOut at
// attemptEnd. Which consumed entry is a run's result is journalOut's to
// say, since a result may be consumed before its run is issued (review
// mxv0g2vn-axsiar F3; R15 allows the positions, judged against journalOut).

const warnClaim = (which) => ({
  mut: { abort: ['aborted'], consume: ['cons'], warn: ['warns'] },
  fresh: () => ({ aborted: [], cons: [], warns: [] }),
  event: (a, e) => {
    if (e.t === 'abort') a.aborted = addTo(a.aborted, e.op);
    if (e.t === 'consume') a.cons.push({ idx: e.entryIdx, pos: e.pos });
    if (e.t === 'warn' && e.which === which) {
      a.warns.push({ runs: e.runs, aborted: a.aborted, pos: e.pos });
    }
  },
  end: (a, item) => (which === 1 ? firstWarning(a, item)
    : secondWarnings(a, item)),
});

// A run a warning may not name: one not aborted before it, never
// executed, or whose result the race consumed before it.
const unnameable = (a, item) => {
  const entered = item.effects.filter((e) => e.entered).map((e) => e.op);
  const cons = consumedIn(a.cons, item.journalOut);
  return (w) => w.runs.find((op) => !w.aborted.includes(op)
    || !entered.includes(op) || resultPosIn(cons, op) < w.pos);
};
const NAMES_BAD = 'warning names a run it may not name';

const firstWarning = (a, item) => {
  if (a.warns.length > 1) return fail('first warning emitted twice');
  const [w] = a.warns;
  if (!w) return null;
  if (!w.runs.length) return fail('first warning names no run');
  const holding = item.effects.filter((e) => e.entered
    && e.settled === null && w.aborted.includes(e.op));
  if (holding.some((e) => !w.runs.includes(e.op))) {
    return fail('first warning omits an aborted run holding the attempt');
  }
  return unnameable(a, item)(w) ? fail(NAMES_BAD) : null;
};

const secondWarnings = (a, item) => {
  const all = a.warns.flatMap((w) => w.runs);
  if (all.some((op, k) => all.indexOf(op) !== k)) {
    return fail('second warning emitted twice for a run');
  }
  return a.warns.some(unnameable(a, item)) ? fail(NAMES_BAD) : null;
};

// =====================================================================

const S13 = S13of(new Set());
const S14d = S14dOf(new Set());
const S15 = S15of(new Set());

/** One online monitor per predicate, with the predicate's id. */
export const monitors = [
  monitor('S1', S1), monitor('S2', S2), monitor('S3', S3), monitor('S4', S4),
  monitor('S6', S6), monitor('S7', S7), P2, P3, P4, P5, P6, P7, P8,
  monitor('S10', S10), monitor('S11', S11), monitor('S12', S12), monitor('S13', S13),
  monitor('S14a', S14a), monitor('S14b', S14b), monitor('S14d', S14d), monitor('S15', S15),
  monitor('S16a', S16a), monitor('S16b', S16b), monitor('S16c', S16c), monitor('S16d', S16d),
  monitor('S16e', S16e), monitor('S16f', S16f), monitor('S17', S17), monitor('S18', S18),
  monitor('S19', S19), monitor('S20', S20), monitor('S21', S21), monitor('S22', S22),
  monitor('S23', S23), monitor('S25', warnClaim(1)), monitor('S26', warnClaim(2)),
  monitor('H', hClaim()),
];

/**
 * The H monitor with the rules named in `off` removed, for the tests that
 * show each rule able to fail (gate integrity).
 */
export const hMonitorWithout = (off) => monitor('H', hClaim(new Set(off)));

const PARTED = { H: hClaim, S13: S13of, S14d: S14dOf, S15: S15of };

/**
 * The monitor of predicate `id` with the rules or parts named in `off`
 * removed (H's rule ids, or a statement's part ids, as the predicate's
 * `withoutRules` takes them), or null if it has no parts.
 */
export const monitorWithout = (id, off) => (PARTED[id]
  ? monitor(id, PARTED[id](new Set(off))) : null);
