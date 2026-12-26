// The H monitor's H0, shape (HISTORY.md, H0; de-21 ruling 3): the
// history decodes against the whole format. The monitor decodes each
// stream item with hschema.mjs as it arrives, the events after the cut
// included, through the frame's `decode` hook: the hook sees the item as
// the stream gave it, before the frame reads any of it (review
// mxuuxod1-uk8nkt F4: a missing journalIn or end, or a null event, no
// longer reaches the frame; F5: an event's own `pos` field is decoded, and
// so rejected, before the frame adds its position). H's other rules take
// only decoded input.
//
// H0 judges the entire stream. After a semantic failure the frame only
// needs the shape of the remaining items to find a later decode failure.

import { isOff } from './hmon.base.mjs';
import { programItemFailure, startFailure, eventFailure, endFailure,
  finalFailure, h0Message, isRecord } from './hschema.mjs';

const h0 = (path) => ({ msg: h0Message(path),
  detail: { path: path.join('.') } });

// The fibers the program declares, as the frame's index lists them.
const declared = (P) => Object.keys(P.daemon);

// The attempt's index among the attempts seen: the summary counts them.
const attemptNo = (x) => x.h0Attempts ?? 0;

// The path at which a stream item fails to decode, else null. Each item is
// decoded whole, its own fields with its contents (review mxuzcp70-rd6nzt
// F2). An event's position is the frame's count of the attempt's events.
// An attempt's end is judged against the journalIn its start gave, which
// the H claim keeps (startH) once that start decoded.
const DECODE = {
  program: (M, item) => programItemFailure(item),
  attemptStart: (M, item) => startFailure(attemptNo(M.x), item),
  event: (M, item) => eventFailure(declared(M.P), attemptNo(M.x),
    M.a.pos, item),
  attemptEnd: (M, item) => endFailure(attemptNo(M.x), item,
    M.a.hjinList),
  invocationEnd: (M, item) => finalFailure(item),
};

// The kinds of item the stream's order allows next (HISTORY.md, "The event
// stream"): the program first; then, between attempts, an attempt's start
// or the invocation's end; within an attempt, an event or its end; after
// the invocation's end, nothing (review mxv0g2vn-axsiar F2).
const allowedNext = (M) => {
  if (M.ended) return [];
  if (M.P === null) return ['program'];
  return M.a ? ['event', 'attemptEnd'] : ['attemptStart', 'invocationEnd'];
};

// An item whose kind is no string, of a kind the format does not list, an
// inherited name such as `constructor` included (an own-property lookup),
// or out of order, fails at its kind: the frame never reads it. The type
// is checked first, since a lookup turns its key into a string and an
// object may throw there (review mxv0g2vn-axsiar F1). Either later check
// alone would catch an inherited kind; both are kept so that neither
// depends on the other.
const kindFits = (M, item) => typeof item.s === 'string'
  && Object.hasOwn(DECODE, item.s) && allowedNext(M).includes(item.s);

const decodeItem = (M, item) => {
  if (!isRecord(item)) return h0([]);
  if (!kindFits(M, item)) return h0(['s']);
  const path = DECODE[item.s](M, item);
  return path && h0(path);
};

// Each attempt that ends is counted, so the next one's paths name it.
const counted = (claim) => (a, item, P, x) => {
  x.h0Attempts = attemptNo(x) + 1;
  return claim.end(a, item, P, x);
};

const SHAPE_STEPS = {
  attemptStart: (M, item) => ({ ...M,
    a: { pos: 0, hjinList: item.journalIn } }),
  event: (M) => ({ ...M, a: { ...M.a, pos: M.a.pos + 1 } }),
  attemptEnd: (M) => ({ ...M, a: null,
    x: { ...M.x, h0Attempts: attemptNo(M.x) + 1 } }),
  invocationEnd: (M) => ({ ...M, ended: true }),
};

const afterVerdict = (M, item) => {
  if (M.verdict.msg.startsWith('H0:')) return M;
  const bad = decodeItem(M, item);
  return bad ? { ...M, verdict: bad } : SHAPE_STEPS[item.s](M, item);
};

/**
 * The H monitor's claim `claim` with H0's decode around it, unless `off`
 * removes H0 (gate integrity).
 */
export const withShape = (off, claim) => {
  if (isOff(off, 'H0')) return claim;
  return { ...claim, decode: decodeItem, end: counted(claim), afterVerdict };
};
