// H3, owed and only owed (HISTORY.md, "What the executor owes"). H3
// computes what is owed from the journal's id entries, result entries and
// command contents, the order of consume events, the release events, K1,
// the latch and the end kind, without reading any recorded cause, and
// then requires equality in both directions with the attaches and
// executor cancels the attempt issued.

import { fail, earliest, same, isId, workAt, stopsIn, holds }
  from './hrule.index.mjs';

const isCallLike = (cmd) => cmd?.c === 'call' || cmd?.c === 'send';
const before = (t, pos) => t !== undefined && t < pos;

// Every call and send the attempt issued, with its owner (Terms, "Owner").
const callsOf = (I) => I.ev.filter((e) => e.t === 'issue' && isCallLike(e.cmd))
  .map((e) => ({ idx: e.cmdIdx, cmd: e.cmd, op: e.cmd.op, pos: e.pos,
    owner: I.P.owner.get(e.cmd.op)?.fiber ?? null }))
  .filter((c, k, all) => all.findIndex((x) => x.idx === c.idx) === k);

/** Terms, "Compensation": a send issued in K1's work or a later turn's. */
export const isCompensation = (I, c) => c.cmd.c === 'send'
  && I.k1?.start != null && c.pos >= I.k1.start;

const consumedAt = (I, idx) =>
  I.ev.find((e) => e.t === 'consume' && e.entryIdx === idx)?.pos;

// The commands whose result completes c: a call itself; a send's attach (a
// send has no result other than its id).
const resultCmds = (I, c) => new Set(c.cmd.c === 'call' ? [c.idx]
  : I.att.journalOut.filter((e) => e.e === 'cmd' && e.cmd.c === 'attach'
    && e.cmd.target === c.cmd.key).map((e) => e.idx));

/** Terms, "Completed": c's result was consumed before `pos`. */
const completed = (I, c, pos) => {
  const of = resultCmds(I, c);
  return I.att.journalOut.some((e) => e.e === 'notif' && of.has(e.of)
    && !isId(e.value) && before(consumedAt(I, e.idx), pos));
};

const firstId = (I, c) => I.att.journalOut
  .filter((e) => e.e === 'notif' && e.of === c.idx && isId(e.value))
  .sort((a, b) => a.idx - b.idx)[0] ?? null;

/** Terms, "Recorded": where c's id was recorded, or Infinity. */
const recordedAt = (I, c) => {
  const q = consumedAt(I, firstId(I, c)?.idx);
  return q !== undefined && I.freeze > q ? q : Infinity;
};

// What the first id of c owes when the race consumes it at `q`.
const idOwes = (I, c, q) => {
  if (c.cmd.c === 'send' && holds(I, c.owner, c.op, q) && I.latch > q) {
    return { cmd: { c: 'attach', op: c.op, target: c.cmd.key },
      fiber: c.owner };
  }
  const released = before(I.times.get(c.op)?.release, q);
  const owes = released && !completed(I, c, q)
    && !(c.cmd.c === 'send' && isCompensation(I, c));
  return owes ? { cmd: { c: 'cancelCall', target: c.idx, by: 'executor' },
    fiber: null } : null;
};

// The next event after `pos`, apart from `done` events.
const nextAfter = (I, pos) =>
  I.ev.find((e) => e.pos > pos && e.t !== 'done') ?? null;

/** Each consumed first id outside the freeze, with what it owes. */
const idObligations = (I) => callsOf(I).flatMap((c) => {
  const entry = firstId(I, c);
  const q = consumedAt(I, entry?.idx);
  if (q === undefined || !(q > c.pos) || !(I.freeze > q)) return [];
  const owed = idOwes(I, c, q);
  return owed ? [{ entryIdx: entry.idx, q, ...owed }] : [];
});

/** Each release of a call or send whose id was recorded, owing a cancel. */
const releaseObligations = (I) => callsOf(I).flatMap((c) => {
  const r = I.times.get(c.op)?.release;
  if (r === undefined || !(recordedAt(I, c) < r) || completed(I, c, r)) {
    return [];
  }
  if (isCompensation(I, c)) return [];
  const w = workAt(I, r);
  return w ? [{ target: c.idx, turn: w.ref, from: r, until: w.end }] : [];
});

const matchesId = (I, e, ob) => !!ob && same(ob.cmd, e.cmd)
  && ob.fiber === e.fiber && nextAfter(I, ob.q)?.pos === e.pos;

const matchesRelease = (e, ob) => !!ob && e.fiber === null
  && same(e.cmd, { c: 'cancelCall', target: ob.target, by: 'executor' })
  && same(e.cause.turn, ob.turn) && e.pos > ob.from && e.pos < ob.until;

// The obligation an issue meets, if it meets one.
const meets = (I, e, obs) => {
  if (e.cause?.by === 'id') {
    const ob = obs.ids.find((o) => o.entryIdx === e.cause.entryIdx);
    return matchesId(I, e, ob) ? ob : null;
  }
  if (e.cause?.by !== 'release') return null;
  const ob = obs.rels.find((o) => o.target === e.cmd?.target);
  return matchesRelease(e, ob) ? ob : null;
};

const owedKind = (e) => e.cmd?.c === 'attach'
  || (e.cmd?.c === 'cancelCall' && e.cmd.by === 'executor')
  || e.cause?.by === 'id' || e.cause?.by === 'release';

const obligations = (I) => ({ ids: idObligations(I),
  rels: releaseObligations(I) });

// Which obligations the attempt's issues meet, each at most once.
const matching = (I) => {
  const obs = obligations(I);
  const met = new Set();
  const extra = I.ev.filter((e) => e.t === 'issue' && owedKind(e))
    .filter((e) => {
      const ob = meets(I, e, obs);
      if (!ob || met.has(ob)) return true;
      met.add(ob);
      return false;
    });
  return { obs, met, extra };
};

/** Every attach and executor cancel meets an obligation. */
export const extra = (I) => earliest(matching(I).extra.map((e) =>
  fail('H3: command issued that nothing owes', e.pos)));

/** Each id obligation is issued next, unless the attempt stops there. */
export const ids = (I) => {
  const { obs, met } = matching(I);
  return earliest(obs.ids.filter((ob) => !met.has(ob)).map((ob) => {
    const next = nextAfter(I, ob.q);
    if (next ? next.t === 'freeze' : I.stops) return null;
    return fail('H3: owed command not issued', next?.pos ?? I.ev.length);
  }));
};

/** Each release obligation is issued in its turn's work. */
export const releases = (I) => {
  const { obs, met } = matching(I);
  return earliest(obs.rels.filter((ob) => !met.has(ob)
    && !stopsIn(I, ob.from, ob.until))
    .map((ob) => fail('H3: owed command not issued', ob.until)));
};

const cancelled = (I, c) => I.ev.some((e) => e.t === 'issue'
  && e.cmd?.c === 'cancelCall' && e.cmd.by === 'executor'
  && e.cmd.target === c.idx);

/** The output rule (S15, S23, §7.7). */
export const output = (I) => {
  if (I.att.end.kind !== 'output') return null;
  const end = I.ev.length;
  const owed = callsOf(I).find((c) => before(I.times.get(c.op)?.release, end)
    && !completed(I, c, end) && !isCompensation(I, c)
    && !(recordedAt(I, c) < end && cancelled(I, c)));
  return owed ? fail('H3: output with a released call not cancelled', end)
    : null;
};

/** No notification of a send carries anything but an invocation id. */
export const sendResult = (I) => {
  const sends = new Set(I.att.journalOut.filter((e) => e.e === 'cmd'
    && e.cmd.c === 'send').map((e) => e.idx));
  const bad = I.att.journalOut.find((e) => e.e === 'notif'
    && sends.has(e.of) && !isId(e.value));
  return bad ? fail('H3: result notification of a send', I.ev.length,
    { entry: bad.idx }) : null;
};
