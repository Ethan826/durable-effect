// H1, placement (HISTORY.md, "Why each event happened"), and the fields'
// presence. Each rule compares a recorded field with the turn, sample and
// consume events, the journal, `rootExit` and the attempt's end, and
// returns its earliest failure or null.

import { fail, earliest, same, isId, workAt, isSampleCmd, stopsIn,
  causeEntry } from './hrule.index.mjs';

const TURN_FIELD = new Set(['deliver', 'interrupt', 'release']);
const HANDLER = new Set(['clock', 'draw', 'rootExit']);
const PLACED_ISSUE = new Set(['fiber', 'release']);
const OP_CMDS = new Set(['run', 'sleep', 'call', 'send', 'attach']);

/** All the new fields are required (approved design §4.1). */
export const fields = (I) => earliest(I.ev.map((e) => {
  if (TURN_FIELD.has(e.t) && e.turn === undefined) {
    return fail('H1: event has no turn field', e.pos);
  }
  return e.t === 'issue' && !e.cause?.by
    ? fail('H2: issue has no cause', e.pos) : null;
}));

/** Terms, "Foreign resumes are out of scope". */
export const foreign = (I) => earliest(I.ev.map((e) =>
  (e.t === 'violation' && e.kind === 'foreign'
    ? fail('H1: a violation of kind foreign', e.pos) : null)));

/**
 * An output or suspended attempt ends at end.at ("the attempt ended"):
 * nothing follows it. A stopping end may be followed by what the cut
 * itself does, which no rule reads.
 */
export const afterEnd = (I) => (!I.stops
  && I.att.trace.length > I.att.end.at + 1
  ? fail('H1: event after an output or suspended end', I.att.end.at + 1)
  : null);

// What H1 compares of a consumed entry: its kind, the command it answers
// and its value.
const entryForm = (x) => ({ e: x?.e ?? null, of: x?.of ?? null,
  v: x?.value ?? null });

/**
 * F1: a consume that carries its entry carries the one journalOut holds
 * at that index. H reads every turn's cause, and K1, from journalOut.
 */
export const consume = (I) => earliest(I.ev.map((e) =>
  (e.t === 'consume' && e.carried !== undefined
    && !same(entryForm(e.carried), entryForm(e.entry))
    ? fail('H1: consumed entry differs from the journal', e.pos) : null)));

// The turn an event names: its `turn` field, or its cause's turn.
const named = (e) => (e.t === 'issue' ? e.cause?.turn : e.turn);
const placed = (e) => TURN_FIELD.has(e.t) && e.turn !== undefined
  || (e.t === 'issue' && PLACED_ISSUE.has(e.cause?.by));
const handlerEvent = (e) => HANDLER.has(e.t)
  || (e.t === 'abort' && e.cause === 'interrupt');

/**
 * Every deliver, interrupt and release, and every issue caused by a fiber
 * or a release, lies in the work of the turn it names; every clock, draw,
 * rootExit and interrupt abort lies in some turn's work.
 */
export const place = (I) => earliest(I.ev.map((e) => {
  const w = workAt(I, e.pos);
  if (placed(e) && !(w && same(w.ref, named(e)))) {
    return fail('H1: event outside the work of the turn it names', e.pos);
  }
  return handlerEvent(e) && !w
    ? fail("H1: handler event outside every turn's work", e.pos) : null;
}));

// A first or journal turn's first issue is its own sample, caused by it,
// unless the attempt stops before any issue.
const firstIssueIsSample = (I, t) => {
  const iss = I.ev.find((e) => e.pos > t.pos && e.t === 'issue');
  if (!iss) return stopsIn(I, t.pos, I.ev.length) ? null : t.pos;
  const own = t.sample?.pos === iss.pos
    && same(iss.cause, { by: 'sample', turn: t.ref });
  return own ? null : iss.pos;
};

/** C14, C19: each first or journal turn issues one sample; no other. */
export const sample = (I) => {
  const turns = I.turns.filter((t) => t.cause !== 'local');
  const owns = new Set(turns.map((t) => t.sample?.pos));
  const stray = I.ev.filter((e) => e.t === 'issue' && isSampleCmd(e.cmd)
    && !owns.has(e.pos)).map((e) => e.pos);
  const bad = [...turns.map((t) => firstIssueIsSample(I, t)), ...stray]
    .filter((p) => p !== null);
  return bad.length
    ? fail("H1: a turn's first issue is not its own sample", Math.min(...bad))
    : null;
};

/** C19: a sample event applies the sample the latest turn issued. */
export const sampleOwner = (I) => earliest(I.ev.map((e) => {
  if (e.t !== 'sample') return null;
  const t = I.turns.filter((x) => x.pos < e.pos).at(-1);
  return t && t.start === e.pos ? null
    : fail('H1: sample applied for a turn that did not issue it', e.pos);
}));

// §7.3: the deadline sleep is the next issue after its run's, in the same
// turn's work, for the run's fiber.
const deadlineAfterRun = (I, e) => {
  const prev = I.ev.filter((x) => x.t === 'issue' && x.pos < e.pos).at(-1);
  const w = workAt(I, e.pos);
  return !!prev && !!w && prev.cmdIdx === e.cause.run
    && workAt(I, prev.pos) === w && prev.fiber === e.fiber;
};

/** H1's deadline rule. */
export const deadline = (I) => earliest(I.ev.map((e) =>
  (e.t === 'issue' && e.cause?.by === 'deadline' && !deadlineAfterRun(I, e)
    ? fail('H1: deadline sleep is not the next issue after its run', e.pos)
    : null)));

/** Terms, "Sleep links": a link lies in its predecessor's turn's work. */
export const link = (I) => earliest(I.ev.map((e) => {
  if (e.t !== 'issue' || e.cause?.by !== 'link') return null;
  const w = workAt(I, e.pos);
  const entry = w ? causeEntry(I, w) : null;
  return entry?.e === 'notif' && entry.of === e.cause.prev ? null
    : fail("H1: next link outside the turn of the previous link's completion",
      e.pos);
}));

// Terms, "Journal turns": a run released before its result was consumed
// is retained, and its result gets no turn.
const retained = (I, entry, cmd) => {
  const r = I.times.get(cmd.op)?.release;
  const q = I.ev.find((e) => e.t === 'consume' && e.entryIdx === entry.idx);
  return cmd.c === 'run' && r !== undefined && r < (q?.pos ?? Infinity);
};

const isCause = (I, entry) => {
  if (entry?.e === 'cancel') return true;
  if (entry?.e !== 'notif' || isId(entry.value)) return false;
  const cmd = I.jmap.get(entry.of)?.cmd;
  return !!cmd && OP_CMDS.has(cmd.c) && I.P.owner.has(cmd.op)
    && !retained(I, entry, cmd);
};

/** A journal turn's cause entry is a cancel or an operation's result. */
export const cause = (I) => earliest(I.turns.map((t) =>
  (t.cause === 'journal' && !isCause(I, causeEntry(I, t))
    ? fail('H1: journal turn caused by an entry that is no cause', t.pos)
    : null)));

/** X6.1, C30, §8: no first or journal turn once closing is latched. */
export const latch = (I) => earliest(I.turns.map((t) =>
  (t.cause !== 'local' && t.pos > I.latch
    ? fail('H1: turn taken after closing latched', t.pos) : null)));

// Closing's local turn is owed once closing is latched, unless the attempt
// stops (Terms: a freeze, or a stopping end; a suspended end is no stop)
// before it (F8).
const unclosed = (I) => I.latch < Infinity && !I.stops
  && I.freeze === Infinity;

/**
 * Closing has exactly one local turn, after the latch; an output end has
 * it, and so does any attempt that latched closing and did not stop.
 */
export const local = (I) => {
  const locals = I.turns.filter((t) => t.cause === 'local');
  const bad = locals.find((t, k) => k > 0 || !(t.pos > I.latch));
  if (bad) return fail("H1: local turn other than closing's one", bad.pos);
  if (locals.length) return null;
  if (I.att.end.kind === 'output') {
    return fail("H1: output without closing's local turn", I.ev.length);
  }
  return unclosed(I)
    ? fail('H1: closing latched without its local turn', I.ev.length) : null;
};

/** Terms, "Ends": an end marked mismatch issued a different command. */
export const mismatch = (I) => {
  if (I.att.end.detail !== 'mismatch') return null;
  const last = I.ev.filter((e) => e.t === 'issue').at(-1);
  const there = I.att.journalIn.find((e) => e.idx === last?.cmdIdx);
  const real = !!last && last.cmdIdx < I.att.journalIn.length
    && there?.e === 'cmd' && !same(there.cmd, last.cmd);
  return real ? null
    : fail('H1: end marked mismatch matches the journal', I.ev.length);
};
