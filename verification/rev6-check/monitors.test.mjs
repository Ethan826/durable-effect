// Self-test for monitors.mjs. Run: node monitors.test.mjs
// Feeds every hand-built history of predicates.test.mjs, as a stream built
// exactly as HISTORY.md's last section defines it, to every monitor, and
// checks that:
// - each monitor's verdict is null exactly when its predicate's is;
// - step never mutates the state it is given;
// - every state is plain JSON (objects, arrays, strings, finite numbers,
//   booleans, null), so states compare by serialization.
// Prints, per monitor, the largest serialized state seen. Exits non-zero on
// any failure.

import { monitors } from './monitors.mjs';
import * as monitorsModule from './monitors.mjs';
import { predicates } from './predicates.mjs';
import { HISTORIES, MESSAGE_CASES, SHAPE_CASES }
  from './predicates.test.mjs';

const streamOf = (history) => [
  { s: 'program', program: history.program },
  ...history.attempts.flatMap((att) => [
    { s: 'attemptStart', n: att.n, journalIn: att.journalIn },
    ...att.trace.map((event) => ({ s: 'event', event })),
    { s: 'attemptEnd', end: att.end, journalOut: att.journalOut, effects: att.effects },
  ]),
  { s: 'invocationEnd', outcome: history.outcome, children: history.children },
];

const isPlain = (v) => {
  if (v === null || typeof v === 'string' || typeof v === 'boolean') return true;
  if (typeof v === 'number') return Number.isFinite(v);
  if (Array.isArray(v)) return v.every(isPlain);
  if (typeof v === 'object' && Object.getPrototypeOf(v) === Object.prototype) {
    return Object.values(v).every((x) => x !== undefined && isPlain(x));
  }
  return false;
};

// The path to the first value in a state that is not plain JSON.
const notPlainAt = (v, path = '') => {
  const leaf = v === null || typeof v !== 'object';
  if (v === undefined || (leaf && !isPlain(v))) return path || '.';
  if (leaf) return null;
  const bad = Object.entries(v).find(([, x]) => !isPlain(x));
  return bad ? notPlainAt(bad[1], `${path}.${bad[0]}`) : path || '.';
};

let failures = 0;
const report = (ok, label, extra = '') => {
  if (!ok) failures += 1;
  if (!ok) console.log(`FAIL ${label}${extra}`);
};

const byId = new Map(predicates.map((p) => [p.id, p]));
report(monitors.length === predicates.length
  && monitors.every((m) => byId.has(m.id)), 'one monitor per predicate, same ids');

const largest = new Map(monitors.map((m) => [m.id, 0]));
let compared = 0;

// One step of monitor `m`, checking that it leaves its input unchanged and
// gives plain JSON.
const checkedStep = (m, label) => (M, item) => {
  const before = JSON.stringify(M);
  const next = m.step(M, item);
  if (JSON.stringify(M) !== before) {
    report(false, `${m.id} mutated its state on ${label}`);
  }
  if (!isPlain(next)) {
    report(false, `${m.id} state is not plain JSON on ${label}`,
      `: at ${notPlainAt(next)}`);
  }
  const size = JSON.stringify(next).length;
  largest.set(m.id, Math.max(largest.get(m.id) ?? 0, size));
  return next;
};

const runMonitor = (m, stream, label) =>
  m.verdict(stream.reduce(checkedStep(m, label), m.init()));

// Disagreements older than de-20, recorded rather than hidden, as
// [history name or its last part, monitor ids]. Each must still disagree
// (or throw), so a fix shows up here.
// - S7's predicate reads the events after the cut (here a consume of an
//   entry missing from journalOut); its monitor judges only within the cut.
// - S7's and S13's monitors read a consume's entry from the trace, as every
//   monitor has; their predicates read journalOut. H rejects the forged
//   entry (H1.consume), and the statements rely on H (review F1).
// - The S8, S12 and S17 monitors keep tables keyed by operation name as
//   plain objects, so an op named `constructor` breaks them (review F5).
const S8_IDS = ['S8.P2', 'S8.P3P9', 'S8.P4', 'S8.P5', 'S8.P6', 'S8.P7',
  'S8.P8'];
const KNOWN_GAPS = [['named:POST_CUT_DELIVERY', ['S7']],
  ['FORGED_CANCEL', ['S7', 'S13']],
  ['SLEEPS_CONSTRUCTOR', [...S8_IDS, 'S12', 'S17']]];
const knownGap = (name, id) => KNOWN_GAPS.some(([n, ids]) =>
  ids.includes(id) && (name === n || name.endsWith(`:${n}`)));

// A monitor's verdict, or { threw } if it threw.
const verdictOf = (m, stream, name) => {
  try { return { got: runMonitor(m, stream, name) }; } catch (error) {
    return { threw: error };
  }
};

// A history that fails H0 does not decode against HISTORY.md's format.
// Only H judges it; the statement monitors may assume decoded input (R30).
const undecoded = (name) => SHAPE_CASES.some((n) => name.endsWith(`:${n}`));

const agreement = (name, h, stream) => (m) => {
  if (m.id !== 'H' && undecoded(name)) return;
  const want = byId.get(m.id).check(h);
  const { got, threw } = verdictOf(m, stream, name);
  const agree = !threw && (want === null) === (got === null);
  if (knownGap(name, m.id)) {
    report(!agree, `known gap: ${m.id} still disagrees on ${name}`);
    return;
  }
  if (threw) {
    report(false, `${m.id} threw on ${name}`, `: ${threw.stack}`);
    return;
  }
  compared += 1;
  report(agree, `${m.id} agrees with its predicate on ${name}`,
    `: predicate ${JSON.stringify(want)}, monitor ${JSON.stringify(got)}`);
};
HISTORIES.forEach(([name, h]) =>
  monitors.forEach(agreement(name, h, streamOf(h))));

// S4's two non-member messages (#59): where the predicate gives one, the
// monitor gives the same, so the two name the same failure.
const NON_MEMBER_MSGS = [
  "race consumed a deadline completion after its run's result",
  'race consumed a result of an operation that is not a member'];
const s4 = monitors.find((m) => m.id === 'S4');
const nonMemberCases = HISTORIES.filter(([, h]) =>
  NON_MEMBER_MSGS.includes(byId.get('S4').check(h)?.msg));
nonMemberCases.forEach(([name, h]) => {
  const want = byId.get('S4').check(h).msg;
  const got = runMonitor(s4, streamOf(h), name)?.msg;
  report(got === want, `S4 monitor message on ${name}`,
    `: predicate "${want}", monitor "${got}"`);
});
report(NON_MEMBER_MSGS.every((msg) => nonMemberCases.some(([, h]) =>
  byId.get('S4').check(h).msg === msg)), 'both S4 non-member messages seen');

// Every rejection predicates.test.mjs names a message for gets the same
// message from the monitor alone (ruling 13), so the two reject for the
// same reason. Removing the rules or parts the case relies on makes the
// monitor accept it, as it makes the predicate (gate integrity), for H,
// S13, S14(d) and S15 alike.
const monitorRemoval = (name, h, id, rules) => {
  const label = `${id} monitor without ${rules.join(', ')} accepts ${name}`;
  const m = monitorsModule.monitorWithout?.(id, rules);
  if (!m) { report(false, label, ': no monitorWithout'); return; }
  const got = runMonitor(m, streamOf(h), name);
  report(got === null, label, `: monitor ${JSON.stringify(got)}`);
};
const monitorMessage = ([name, h, id, msg, rules]) => {
  const m = monitors.find((x) => x.id === id);
  const got = runMonitor(m, streamOf(h), name)?.msg;
  report(got === msg, `${id} monitor message on ${name}`,
    `: want "${msg}", monitor "${got}"`);
  if (rules) monitorRemoval(name, h, id, rules);
};
MESSAGE_CASES.forEach(monitorMessage);

// Gate integrity: the agreement check must be able to fail. A monitor that
// never sees trace events must disagree with its predicate somewhere.
const blind = (m) => ({ ...m, step: (M, item) => (item.s === 'event' ? M : m.step(M, item)) });
['S7', 'S8.P2', 'S12'].forEach((id) => {
  const m = blind(monitors.find((x) => x.id === id));
  const disagree = HISTORIES.filter(([, h]) =>
    (byId.get(id).check(h) === null) !== (runMonitor(m, streamOf(h), 'blind') === null));
  report(disagree.length > 0, `a blind ${id} monitor is caught`);
  console.log(`blind ${id} monitor disagrees on ${disagree.length} histories`);
});

const rejected = HISTORIES.reduce((n, [, h]) =>
  n + predicates.filter((p) => p.check(h) !== null).length, 0);
console.log(`${HISTORIES.length} histories x ${monitors.length} monitors: ${compared} verdicts compared, ${rejected} of them rejections`);
console.log('largest serialized state per monitor (bytes):');
[...largest].forEach(([id, size]) => console.log(`  ${id.padEnd(8)} ${size}`));
console.log(failures ? `\n${failures} failure(s)` : '\nall passed');
process.exit(failures ? 1 : 0);
