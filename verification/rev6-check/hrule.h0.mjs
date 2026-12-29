// H0, shape (HISTORY.md, H0; de-21 ruling 3): H's input domain is the
// histories that decode against the whole format. The predicate decodes
// the whole history with hschema.mjs before any rule reads a field.
import { historyFailure, h0Message } from './hschema.mjs';

const tagged = (f, n) => f && { msg: f.msg, detail: { attempt: n,
  ...f.detail } };

// The first semantic failure, in attempt order.
const firstInAttempts = (judge, history) => {
  const next = (found, att) =>
    found ?? tagged(judge(history.program, att), att.n);
  return history.attempts.reduce(next, null);
};

/**
 * H on a whole history: H0's decode, then `judge` (H1 to H7 on one
 * attempt) on each attempt in order. With `withH0` false the
 * decode is skipped, so a test can show what the later rules alone decide.
 */
export const decodedThen = (judge, withH0) => (history) => {
  const path = withH0 ? historyFailure(history) : null;
  return path === null ? firstInAttempts(judge, history)
    : { msg: h0Message(path), detail: { path: path.join('.') } };
};
