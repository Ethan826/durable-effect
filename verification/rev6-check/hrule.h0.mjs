// H0, shape (HISTORY.md, H0; de-21 ruling 3): H's input domain is the
// histories that decode against the whole format. The predicate decodes
// the whole history with hschema.mjs before any rule reads a field; H1 to
// H7 then judge only attempts that decoded. Which failure H reports
// follows the owner's ruling R13: every rule after H0 is settled only at
// its attempt's end, so a failure in an earlier attempt wins over anything
// in a later one, and within one attempt H0's failure wins.

import { historyFailure, h0Message } from './hschema.mjs';

// How many attempts, from the first, decoded before the path that failed.
// historyFailure decodes in the stream's order, so: none for the root or
// the program, k for attempt k, none when `attempts` itself fails, and all
// of them for a field of the root after the attempts (review mxuzcp70-rd6nzt
// F1: a fault after the attempts no longer implies they decoded).
const decodedAttempts = (history, path) => {
  if (path === null) return history.attempts.length;
  if (path.length === 0 || path[0] === 'program') return 0;
  if (path[0] !== 'attempts') return history.attempts.length;
  return typeof path[1] === 'number' ? path[1] : 0;
};

const tagged = (f, n) => f && { msg: f.msg, detail: { attempt: n,
  ...f.detail } };

// The first attempt's failure among the attempts that decoded, else null;
// no attempt after a failing one is judged. With none decoded, `attempts`
// is not read at all: it may be missing (review mxuuxod1-uk8nkt F6).
const firstInAttempts = (judge, history, count) => (count === 0 ? null
  : history.attempts.slice(0, count).reduce((found, att) =>
    found ?? tagged(judge(history.program, att), att.n), null));

/**
 * H on a whole history: H0's decode, then `judge` (H1 to H7 on one
 * attempt) on each attempt that decoded, in order. With `withH0` false the
 * decode is skipped, so a test can show what the later rules alone decide.
 */
export const decodedThen = (judge, withH0) => (history) => {
  const path = withH0 ? historyFailure(history) : null;
  const before = firstInAttempts(judge, history,
    decodedAttempts(history, path));
  if (before || path === null) return before;
  return { msg: h0Message(path), detail: { path: path.join('.') } };
};
