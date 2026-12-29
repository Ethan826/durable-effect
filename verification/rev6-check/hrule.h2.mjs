// H2, who issued it (HISTORY.md, "Why each event happened"). Each rule
// compares an issue's cause with the program text and the attempt's other
// issues, and returns its earliest failure or null.

import { fail, earliest, isSampleCmd, workAt, stopsIn, causeEntry }
  from './hrule.index.mjs';

const MAX_LINK = 2;

const issues = (I) => I.ev.filter((e) => e.t === 'issue');
const isDeadline = (cmd) => cmd?.c === 'sleep' && cmd.op === 'deadline';
const sleepIssues = (I, op, pos) => issues(I).filter((e) => e.pos < pos
  && e.cmd?.c === 'sleep' && e.cmd.op === op);

// The causes a command can have: a turn's sample, a run's deadline, an
// attach or the executor's cancel (owed, H3), a later link of a sleep
// already issued, or else handler code.
const causesFor = (I, e) => {
  const cmd = e.cmd;
  if (isSampleCmd(cmd)) return ['sample'];
  if (isDeadline(cmd)) return ['deadline'];
  if (cmd?.c === 'attach') return ['id'];
  if (cmd?.c === 'cancelCall') return ['id', 'release'];
  return cmd?.c === 'sleep' && sleepIssues(I, cmd.op, e.pos).length
    ? ['link'] : ['fiber'];
};

/** An issue's cause is one its command can have. */
export const by = (I) => earliest(issues(I).map((e) =>
  (causesFor(I, e).includes(e.cause?.by) ? null
    : fail('H2: cause does not fit the command', e.pos))));

/** A sample is `{ c: "run", op: "sample" }` for no fiber. */
export const sample = (I) => earliest(issues(I).map((e) =>
  (e.cause?.by === 'sample' && !(isSampleCmd(e.cmd) && e.fiber === null)
    ? fail('H2: sample issue is not a sample for no fiber', e.pos) : null)));

// The first link of a sleep longer than 2 ms is 2 ms long.
const fits = (st, cmd) => {
  if (st.s === 'run') return cmd.c === 'run';
  if (st.s === 'sleep') {
    return cmd.c === 'sleep' && cmd.ms === Math.min(st.ms, MAX_LINK);
  }
  return cmd.c === 'call' || cmd.c === 'send';
};

const byFiber = (I) => issues(I).filter((e) => e.cause?.by === 'fiber');

/**
 * A fiber's issue matches a statement of that fiber's body with its op,
 * and each statement's command is issued at most once per attempt.
 */
export const stmt = (I) => earliest(byFiber(I).map((e, k, all) => {
  const st = I.P.fibers.get(e.fiber)?.stmts.find((s) => s.op === e.cmd?.op);
  if (!st || !e.cmd || !fits(st, e.cmd)) {
    return fail('H2: command matches no statement of its fiber', e.pos);
  }
  return all.slice(0, k).some((x) => x.cmd?.op === e.cmd.op)
    ? fail('H2: statement issued twice', e.pos) : null;
}));

// The ms of the next link: the rest of the sleep, at most 2 ms.
const nextLinkMs = (I, e) => {
  const st = I.P.owner.get(e.cmd.op)?.st;
  const done = sleepIssues(I, e.cmd.op, e.pos)
    .reduce((sum, x) => sum + x.cmd.ms, 0);
  return st?.s === 'sleep' ? Math.min(MAX_LINK, st.ms - done) : 0;
};

const linkFits = (I, e) => {
  const prev = sleepIssues(I, e.cmd?.op, e.pos).at(-1);
  const ms = nextLinkMs(I, e);
  return !!prev && prev.cmdIdx === e.cause.prev && prev.fiber === e.fiber
    && ms > 0 && e.cmd.ms === ms;
};

const links = (I) => issues(I).filter((e) => e.cause?.by === 'link');

// The completion of link `cmdIdx` comes before the sleep's last link.
const beforeLast = (I, cmdIdx) => {
  const iss = issues(I).find((e) => e.cmdIdx === cmdIdx);
  const st = I.P.owner.get(iss?.cmd?.op)?.st;
  if (iss?.cmd?.c !== 'sleep' || st?.s !== 'sleep') return false;
  const upTo = [...sleepIssues(I, iss.cmd.op, iss.pos), iss];
  return upTo.reduce((sum, x) => sum + x.cmd.ms, 0) < st.ms;
};

/** Whether a journal entry completes a sleep link before the last. */
export const completesEarlyLink = (I, entry) =>
  entry?.e === 'notif' && beforeLast(I, entry.of);

// A link turn's next link, owed unless the attempt stops in its work.
const linkOwed = (I, t) => {
  const entry = causeEntry(I, t);
  if (t.start === null || !completesEarlyLink(I, entry)) return null;
  const issued = links(I).some((e) => e.cause.prev === entry.of);
  return issued || stopsIn(I, t.start, t.end) ? null
    : fail('H2: next link not issued', t.end);
};

/** Terms, "Sleep links": exactly one next link, of the right length. */
export const link = (I) => earliest([
  ...links(I).map((e, k, all) => {
    if (all.slice(0, k).some((x) => x.cause.prev === e.cause.prev)) {
      return fail('H2: two next links for one completion', e.pos);
    }
    return linkFits(I, e) ? null
      : fail('H2: link does not continue its sleep', e.pos);
  }),
  ...I.turns.map((t) => linkOwed(I, t))]);

const deadlineOf = (I, cmd) => {
  const st = I.P.owner.get(cmd?.op)?.st;
  return cmd?.c === 'run' && st?.deadline !== undefined ? st.deadline : null;
};

const deadlineFits = (I, e, k, all) => {
  const run = issues(I).find((x) => x.pos < e.pos && x.cmdIdx === e.cause.run);
  const ms = deadlineOf(I, run?.cmd);
  return ms !== null && isDeadline(e.cmd) && e.cmd.ms === ms
    && !all.slice(0, k).some((x) => x.cause.run === e.cause.run);
};

// Each issued run whose statement declares a deadline has its deadline
// sleep, unless the attempt stops in that turn's work before it.
const deadlineOwed = (I, run, sleeps) => {
  if (deadlineOf(I, run.cmd) === null) return null;
  if (sleeps.some((e) => e.cause.run === run.cmdIdx)) return null;
  const end = workAt(I, run.pos)?.end ?? I.ev.length;
  return stopsIn(I, run.pos, end) ? null
    : fail('H2: run issued without its deadline sleep', end);
};

/** H2's deadline rule: the sleep fits its run; each run has one. */
export const deadline = (I) => {
  const sleeps = issues(I).filter((e) => e.cause?.by === 'deadline');
  return earliest([
    ...sleeps.map((e, k, all) => (deadlineFits(I, e, k, all) ? null
      : fail('H2: deadline sleep does not fit its run', e.pos))),
    ...issues(I).map((run) => deadlineOwed(I, run, sleeps))]);
};
