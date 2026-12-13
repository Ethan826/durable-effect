// The index the check H reads (HISTORY.md, "Why each event happened"): the
// program's statements and, for each attempt, its events up to its end,
// its turns with their work, the latch, K1 and who holds what. All of it
// comes from the journal, the program and events that carry no new field;
// the rules in hrule.h1.mjs to hrule.h67.mjs compare the new fields with
// it. Shares no code with the model or the monitors.

const OPS = new Set(['run', 'sleep', 'call']);
const STOP_FREE = new Set(['output', 'suspended']);
const INTERRUPTS = new Set(['cancel', 'exit', 'closing']);

/** Whether a value is an invocation id. */
export const isId = (v) => !!v && typeof v === 'object' && 'invocationId' in v;

const canon = (v) => {
  if (Array.isArray(v)) return v.map(canon);
  if (!v || typeof v !== 'object') return v;
  return Object.fromEntries(Object.keys(v).sort().map((k) => [k, canon(v[k])]));
};

/** Structural equality of two JSON values. */
export const same = (a, b) =>
  JSON.stringify(canon(a)) === JSON.stringify(canon(b));

/** A failure of H: its message names the invariant (H1 to H7). */
export const fail = (msg, pos, detail = {}) =>
  ({ msg, detail: { pos, ...detail } });

/** The earliest failure in a list, by trace position. */
export const earliest = (failures) => failures.filter(Boolean)
  .sort((a, b) => a.detail.pos - b.detail.pos)[0] ?? null;

// ------------------------------------------------------------- program

// Records a statement of one fiber: those that start an operation, its
// races, and the operations of awaits and races outside every region and
// finalizer ("free": an interruption can take effect there).
const visit = (out, guarded) => (st) => {
  if (OPS.has(st.s)) out.stmts.push(st);
  if (st.s === 'await' && !guarded) out.free.add(st.op);
  if (st.s === 'race') out.races.push(st.ops);
  if (st.s === 'race' && !guarded) st.ops.forEach((op) => out.free.add(op));
  if (st.s === 'uninterruptible') visitRegion(out, st.body, []);
  if (st.s === 'ensuring') visitRegion(out, st.finalizer, st.body, guarded);
};

// A region: its guarded statements, and an ensuring body's statements,
// which keep the guard around them.
const visitRegion = (out, guardedStmts, body, guarded = true) => {
  out.region = true;
  body.forEach(visit(out, guarded));
  guardedStmts.forEach(visit(out, true));
};

const fiberIndex = (f) => {
  const out = { id: f.id, daemon: !!f.daemon, region: false, stmts: [],
    races: [], free: new Set() };
  f.body.forEach(visit(out, false));
  return out;
};

/**
 * The program as written (for H0), each fiber's statements, and each
 * operation's owner.
 */
export const programIndex = (program) => {
  const fibers = new Map(program.fibers.map((f) => [f.id, fiberIndex(f)]));
  const owner = new Map();
  fibers.forEach((f) => f.stmts.forEach((st) =>
    owner.set(st.op, { fiber: f.id, st })));
  return { program, fibers, owner, root: program.fibers[0]?.id ?? 'f0' };
};

// ------------------------------------------------------------- attempt

/** Whether the attempt stops at its end (Terms, "Stops"). */
export const stopsAtEnd = (end) =>
  !STOP_FREE.has(end.kind) || end.detail === 'mismatch';

/** Whether a command is a turn's clock sample. */
export const isSampleCmd = (cmd) => cmd?.c === 'run' && cmd.op === 'sample';

const journalCmd = (jmap, idx) =>
  (jmap.get(idx)?.e === 'cmd' ? jmap.get(idx).cmd : null);

// An event with its position, an issue's command (its own, else the
// journal's) and a consume's entry as journalOut holds it, so that every
// turn's cause, and K1, come from the persisted journal (F1). The entry
// the consume itself carried is kept as `carried`, for H1 to compare.
const withContents = (jmap) => (e, pos) => {
  if (e.t === 'issue') {
    return { ...e, pos, cmd: e.cmd ?? journalCmd(jmap, e.cmdIdx) };
  }
  if (e.t !== 'consume') return { ...e, pos };
  return { ...e, pos, carried: e.entry,
    entry: jmap.get(e.entryIdx) ?? null };
};

// The events up to the attempt's end.
const eventsOf = (att, jmap) => att.trace.slice(0, att.end.at + 1)
  .map(withContents(jmap));

const isWorkEnd = (e) => e.t === 'consume' || e.t === 'turn';

// A first or journal turn's own sample: the first issue after its turn
// event, if that is a sample issued before the next turn event.
const ownSample = (ev, t, next) => {
  if (t.cause === 'local') return null;
  const iss = ev.find((e) => e.pos > t.pos && e.t === 'issue');
  return iss && iss.pos < next && isSampleCmd(iss.cmd) ? iss : null;
};

// Where the turn's work begins (Terms, "A turn's work"): at the sample
// event applying its own sample, or at a local turn's turn event.
const workStart = (ev, t, own, next) => {
  if (t.cause === 'local') return t.pos;
  const s = own && ev.find((e) => e.pos > own.pos && e.t === 'sample'
    && e.cmdIdx === own.cmdIdx);
  return s && s.pos < next ? s.pos : null;
};

const buildTurns = (ev) => {
  const ts = ev.filter((e) => e.t === 'turn');
  return ts.map((t, k) => {
    const next = ts[k + 1]?.pos ?? ev.length;
    const sample = ownSample(ev, t, next);
    const start = workStart(ev, t, sample, next);
    const end = start === null ? null
      : ev.find((e) => e.pos > start && isWorkEnd(e))?.pos ?? ev.length;
    const ref = t.cause === 'journal' ? t.entryIdx : t.cause;
    return { pos: t.pos, cause: t.cause, entryIdx: t.entryIdx, ref, next,
      sample, start, end };
  });
};

const firstPos = (ev, pick) => ev.find(pick)?.pos ?? Infinity;

/**
 * A journal turn's cause: the entry it names, as the race consumed it
 * before the turn began (§3: a turn takes the head of the cause queue,
 * which holds consumed entries), else null.
 */
export const causeEntry = (I, t) => (t.cause === 'journal'
  ? I.ev.find((e) => e.t === 'consume' && e.entryIdx === t.entryIdx
    && e.pos < t.pos)?.entry ?? null : null);

// The times an event marks for its operation: an issue of a run, sleep,
// call or send is its first issue, and any issue of it counts for H7.
const marks = (e) => {
  if (e.t === 'deliver' || e.t === 'release') return [e.t];
  if (e.t !== 'issue' || e.cmd?.op === undefined) return [];
  const starts = OPS.has(e.cmd.c) || e.cmd.c === 'send';
  return starts ? ['issue', 'anyIssue'] : ['anyIssue'];
};

// Each operation's first issue, delivery and release in the attempt.
const opTimes = (ev) => {
  const times = new Map();
  const at = (op) => times.get(op) ?? times.set(op, {}).get(op);
  ev.forEach((e) => marks(e).forEach((k) => {
    const t = at(e.t === 'issue' ? e.cmd.op : e.op);
    t[k] ??= e.pos;
  }));
  return times;
};

/** One attempt's index for H. */
export const attemptIndex = (P, att) => {
  const jmap = new Map(att.journalOut.map((e) => [e.idx, e]));
  const ev = eventsOf(att, jmap);
  const turns = buildTurns(ev);
  const rootExit = firstPos(ev, (e) => e.t === 'rootExit');
  const violation = firstPos(ev, (e) => e.t === 'violation');
  const k1 = turns.find((t) => causeEntry({ ev }, t)?.e === 'cancel') ?? null;
  return { P, att, jmap, ev, turns, rootExit, violation, k1,
    latch: Math.min(rootExit, violation), times: opTimes(ev),
    freeze: firstPos(ev, (e) => e.t === 'freeze'), stops: stopsAtEnd(att.end) };
};

// ------------------------------------------------------------- queries

/** The turn whose work contains a position, if any. */
export const workAt = (I, pos) => I.turns.find((t) => t.start !== null
  && t.start <= pos && pos < t.end) ?? null;

/**
 * Whether the attempt stops (Terms) in [from, until): a freeze there, or
 * an end that stops when `until` is the attempt's end.
 */
export const stopsIn = (I, from, until) => (I.freeze >= from
  && I.freeze < until) || (until >= I.ev.length && I.stops);

/** The command of journal index `idx`, as issued, else as journaled. */
export const cmdOf = (I, idx) => I.ev.find((e) => e.t === 'issue'
  && e.cmdIdx === idx)?.cmd ?? journalCmd(I.jmap, idx);

const before = (t, pos) => t !== undefined && t < pos;

/** Whether `fiber` holds `op` just before `pos` (Terms, "Owner"). */
export const holds = (I, fiber, op, pos) => {
  const t = I.times.get(op) ?? {};
  return I.P.owner.get(op)?.fiber === fiber && before(t.issue, pos)
    && !before(t.deliver, pos) && !before(t.release, pos);
};

/** The operations `fiber` holds just before `pos`, in program order. */
export const heldBy = (I, fiber, pos) => [...I.P.owner.keys()]
  .filter((op) => holds(I, fiber, op, pos));

/** Whether `fiber` was interrupted (Terms) before `pos`. */
export const interruptedBefore = (I, fiber, pos) => I.ev.some((e) =>
  e.t === 'interrupt' && e.fiber === fiber && INTERRUPTS.has(e.cause)
  && e.pos < pos);

/** Closing's local turn, if any. */
export const localTurn = (I) => I.turns.find((t) => t.cause === 'local')
  ?? null;
