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
import { HISTORIES, MESSAGE_CASES, LOOKUP_CASES, REJECTED_HISTORIES }
  from './predicates.test.mjs';
import { historyFailure } from './hschema.mjs';
import { checkSource } from '../../scripts/style-gate.ts';
import { readFileSync, readdirSync } from 'node:fs';

const streamOf = (history) => [
  { s: 'program', program: history.program },
  ...history.attempts.flatMap((att) => [
    { s: 'attemptStart', n: att.n, journalIn: att.journalIn },
    ...att.trace.map((event) => ({ s: 'event', event })),
    { s: 'attemptEnd', end: att.end, journalOut: att.journalOut,
      effects: att.effects },
  ]),
  { s: 'invocationEnd', outcome: history.outcome,
    children: history.children },
];

const SCALARS = new Set(['string', 'boolean']);
const isPlain = (v) => {
  if (v === null || SCALARS.has(typeof v)) return true;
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
  && monitors.every((m) => byId.has(m.id)),
'one monitor per predicate, same ids');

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

// de-21 fixed the three disagreements older than de-20 that this file
// recorded as known gaps: POST_CUT_DELIVERY (S7), SLEEPS_CONSTRUCTOR (the
// S8, S12 and S17 monitors) and FORGED_CANCEL (S7 and S13, whose monitors
// now judge a consumed entry from journalOut, as their predicates do;
// R15). Every history is now compared, none exempt.

// A monitor's verdict, or { threw } if it threw.
const verdictOf = (m, stream, name) => {
  try { return { got: runMonitor(m, stream, name) }; } catch (error) {
    return { threw: error };
  }
};

// A history that fails H0 does not decode against HISTORY.md's format.
// Only H judges it; the statement monitors may assume decoded input (R30).
const undecoded = (h) => historyFailure(h) !== null;

const agreement = (name, h, stream) => (m) => {
  if (m.id !== 'H' && undecoded(h)) return;
  const want = byId.get(m.id).check(h);
  const { got, threw } = verdictOf(m, stream, name);
  const agree = !threw && (want === null) === (got === null);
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

const rejectedVerdicts = (name, h, stream) => (m) => {
  const want = byId.get(m.id).check(h);
  const { got, threw } = verdictOf(m, stream, name);
  report(!threw, `${m.id} judges ${name}`, threw?.stack ?? '');
  if (m.id === 'H') {
    report(want !== null && want?.msg === got?.msg,
      `H rejects ${name} with the same message`);
  }
};
const checkRejected = ([name, h]) => {
  const onlyH = (m) => m.id === 'H';
  const checks = undecoded(h) ? monitors.filter(onlyH) : monitors;
  checks.forEach(rejectedVerdicts(name, h, streamOf(h)));
};
REJECTED_HISTORIES.forEach(checkRejected);

// S4's two non-member messages (#59): where the predicate gives one, the
// monitor gives the same, so the two name the same failure.
const NON_MEMBER_MSGS = [
  "race consumed a deadline completion after its run's result",
  'race consumed a result of an operation that is not a member'];
const s4 = monitors.find((m) => m.id === 'S4');
// The histories that decode: the statements' domain (R30, de-21).
const DECODED = HISTORIES.filter(([, h]) => !undecoded(h));
const nonMemberCases = DECODED.filter(([, h]) =>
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
// message from the monitor alone, so the two reject for the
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

// Ruling 6's lookup test. H0 rejects an operation named after a property
// of Object.prototype, but that cannot show the monitors' own tables were
// fixed: these histories do not decode, and every statement monitor still
// runs on them without throwing and agrees with its predicate, because
// every table keyed by operation name is read through an own-property
// lookup and written as an own key.
const lookupCase = ([name, h]) => monitors.filter((m) => m.id !== 'H')
  .forEach((m) => {
    const want = byId.get(m.id).check(h);
    const { got, threw } = verdictOf(m, streamOf(h), name);
    report(!threw && (want === null) === (got === null),
      `${m.id} keys ${name}'s operations as own entries`,
      `: ${threw ? threw.stack : `monitor ${JSON.stringify(got)}`}`);
  });
LOOKUP_CASES.forEach(lookupCase);

// Review mxuzcp70-rd6nzt F2: the H monitor decodes each stream item whole,
// its envelope as well as its contents, and dispatches on its kind by an
// own-property lookup. A malformed item gets H0's message, with the path
// that failed, and never a throw: an excess field (on an attempt's items
// the path is the attempt's, on the program's the root's), an unlisted or
// inherited kind (`s`), an item that is no object (the root), and an item
// out of the stream's order (`s`).
const exitCall = HISTORIES.find(([name]) => name === 'EXIT_CALL')[1];
const exitStream = streamOf(exitCall);
const withItem = (k, item) => [...exitStream.slice(0, k), item,
  ...exitStream.slice(k)];
const withField = (k, extra) => exitStream.map((item, i) =>
  (i === k ? { ...item, ...extra } : item));
const lastEvent = exitStream.length - 3;
const H0_STREAMS = [
  ['an excess field on attemptStart', withField(1, { extra: 1 }),
    'attempts.0.extra'],
  ['an excess field on an event item', withField(2, { extra: 1 }),
    'attempts.0.trace.0.extra'],
  ['an excess field on attemptEnd', withField(lastEvent + 1, { extra: 1 }),
    'attempts.0.extra'],
  ['an excess field on program', withField(0, { extra: 1 }), 'extra'],
  ['an excess field on invocationEnd',
    withField(exitStream.length - 1, { extra: 1 }), 'extra'],
  ['an unlisted kind', withItem(2, { s: 'impossible' }), 's'],
  ['an inherited kind', withItem(2, { s: 'constructor' }), 's'],
  ['an inherited kind first', withItem(0, { s: 'toString' }), 's'],
  ['a null item', withItem(2, null), 'its root'],
  ['an item with no kind', withItem(2, {}), 's'],
  ['an event before the attempt', withItem(1, exitStream[2]), 's'],
  ['an attempt before the program', exitStream.slice(1), 's'],
  ['a second program', withItem(1, exitStream[0]), 's'],
  ['an end outside an attempt', withItem(1, exitStream[lastEvent + 1]), 's'],
  // Review mxv0g2vn-axsiar F1: a kind that is no string fails at `s`,
  // before any lookup could coerce it to a key; F2: invocationEnd is the
  // stream's last item, so anything after it fails at `s`.
  ['a kind with no toString', withItem(2, { s: { toString: null } }), 's'],
  ['a number for a kind', withItem(2, { s: 5 }), 's'],
  ['a list for a kind', withItem(0, { s: ['program'] }), 's'],
  ['a second invocationEnd', [...exitStream, exitStream.at(-1)], 's'],
  ['an attempt after invocationEnd', [...exitStream, exitStream[1]], 's'],
  ['an event after invocationEnd', [...exitStream, exitStream[2]], 's'],
];
const doneSameTurn = ([name]) => name === 'DONE_SAME_TURN';
const doneStream = streamOf(HISTORIES.find(doneSameTurn)[1]);
const prematureEnd = [...doneStream.slice(0, 2), doneStream.at(-2),
  ...doneStream.slice(2)];
const hMonitor = monitors.find((m) => m.id === 'H');
H0_STREAMS.forEach(([what, stream, path]) => {
  const want = `H0: history does not decode at ${path}`;
  const { got, threw } = verdictOf(hMonitor, stream, what);
  report(!threw && got?.msg === want, `H monitor rejects ${what} with`
    + ` "${want}"`, `: ${threw ? threw.stack : `got ${got?.msg}`}`);
});
const prematureVerdict = verdictOf(hMonitor, prematureEnd, 'premature end');
report(prematureVerdict.got?.msg === 'H0: history does not decode at s',
  'H0 rejects trace events after a premature attemptEnd',
  `: got ${prematureVerdict.got?.msg}`);

// The house limits (AGENTS.md), as the repository's style gate counts
// them. Every module de-21 created meets the gate in full. The four large
// modules are over the length limit already and may stay so; in them,
// every top-level declaration meets the gate, apart from the older
// declarations, named in OLDER, that de-21 did not change and that were
// over the limits before it (review mxv0g2vn-axsiar F7: a list
// of the declarations held missed changed ones; now a new or changed
// declaration is held without being listed). An older entry that meets
// the gate fails too, so the list only shrinks. A declaration's lines run
// from its `const` to the line before the next top-level declaration.
const checkedModule = (f) => /^(?:hschema|hmon|hrule)(?:\..+)?\.mjs$/
  .test(f) || f === 'agreement.test.mjs';
const CHECKER_MODULES = readdirSync(new URL('.', import.meta.url))
  .filter(checkedModule).sort();
// The older declarations over the limits, by module: each was over them
// at 634d8c0 and de-21 left it unchanged (read from `git diff 634d8c0`).
const OLDER_MONITORS = `same sortKeys fail def pend classify trackBase
  runResult outputIdx copyBase openTurn noteTurn OBSERVABLE agreeUpTo S1 S3
  S10 prefixOk orderOk issuerStable quietFrozen clockFresh P2 P4
  withinBound P7 S14a valueFits
  rerunClaim unjournaled S16f S16c S16bRerun S16b lifeS16b settleS16b
  endS16b signalVerdict reAbortVerdict S21 S22 monitors`;
const OLDER_PREDICATES = `classify buildIndex matchTurns attemptProjection
    comparable compareProjections issuedInJournalOrder issueList S2
    definiteMember pendingAt turnTakesItsCause turnsInQueueOrder
    noCauseSkipped sampleIn clockFacts linkCreditedInOrder sleepLinksSum
    P5 withinP6 P7 oneSamplePerTurn releasedAddsNothing
    retiredChangesNothing consumedInJournalOrder deliveredInJournalOrder
    interruptInJournalOrder droppedWithoutTurn callsAfterCancelAreSends
    absorbedAfterExit S14a sendEntries oneInvocationId attachedOnce
    compChildIntact cancelledNotDelivered expectedValue journaledNotRerun
    retriedAttempt frozenAfterRetrySettle freezeAtFirstRetrySettle
    settledAtOnce freezeAtFirstRetryDone proposedInOrder S16b S16c
    unjournaledRuns S16f retainedRun deadlineConsumePos abortJustified
    classifiedByOwnRecord deadlineMatchesProgram S19 entryRespectsSignal
    refusedJournaled journaledAborts gateRespected samplesPassGate
    outcomeOfAttempt finalOutcome nothingAfterHardStop
    endedAbortsExecuting afterCutNotJournaled
    childrenOnlyCancelledByCommand liveAtExit outputWaited exitOutput
    refusedIsDefect cancelledExitIsCancellation namesOnlyAbortedUnsettled
    S25 S26 P acrossHistories pairPredicates cancelTags sleepTags
    programTags attemptTags folding unjudgeable missingFields`;
const OLDER_PREDICATE_TESTS = `T edit CRASH_PROGRAM FREEZE CALL409
  CANCEL_PROGRAM CANCEL ORDER_PROGRAM DEADLINE_PROGRAM DEADLINE_J REABORT
  RETAINED UNSTARTED SLEEPS CHAIN RACE_SLEEP SUSP KILLED EXIT_RUN EXIT_CALL
  EXIT_REABORT CLOSE_REABORT GATE_OK GATE_BAD SAMPLE_OK SAMPLE_WAIT RETRY2
  RETRY_ENTERS LIFE_REPLAY RETRY_LATE_OK DONE_HELD TWO_RETRY
  RECANCEL_PROGRAM RECANCEL_J0 RECANCEL_CHILD RECANCEL_OK VALID
  withoutIssue FREEZE_REFUSED PAIR_CASES`;
const OLDER = { 'monitors.mjs': OLDER_MONITORS,
  'predicates.mjs': OLDER_PREDICATES,
  'predicates.test.mjs': OLDER_PREDICATE_TESTS, 'monitors.test.mjs': '' };
const textOf = (f) => readFileSync(new URL(`./${f}`, import.meta.url),
  'utf8');
const shownBreach = (b) => `${b.file}:${b.line} ${b.rule} ${b.detail}`;
const checkModule = (f) => {
  const breaches = checkSource(f, textOf(f));
  report(breaches.length === 0, `${f} meets the style gate`,
    `: ${breaches.map(shownBreach).join('; ')}`);
};
CHECKER_MODULES.forEach(checkModule);

const TOP = /^(?:export )?const (\w+)/;
// Each top-level declaration as [name, first line, last line].
const declarationsOf = (lines) => {
  const starts = lines.map((l, i) => [l.match(TOP)?.[1], i + 1])
    .filter(([name]) => name);
  return starts.map(([name, from], k) =>
    [name, from, (starts[k + 1]?.[1] ?? lines.length + 1) - 1]);
};
// The declarations of module `f` with a breach, by name.
const breachedIn = (f) => {
  const text = textOf(f);
  const breaches = checkSource(f, text)
    .filter((b) => b.rule !== 'module-lines');
  const within = (from, to) => (b) => b.line >= from && b.line <= to;
  return declarationsOf(text.split('\n'))
    .map(([name, from, to]) => [name, breaches.filter(within(from, to))])
    .filter(([, mine]) => mine.length > 0);
};
Object.entries(OLDER).forEach(([f, names]) => {
  const breached = breachedIn(f);
  const older = names.split(/\s+/).filter(Boolean);
  breached.filter(([name]) => !older.includes(name)).forEach(([name, b]) =>
    report(false, `${f} ${name} meets the style gate`,
      `: ${b.map(shownBreach).join('; ')}`));
  older.filter((name) => !breached.some(([n]) => n === name))
    .forEach((name) => report(false, `${f} older ${name} still breaches`,
      ': remove it from OLDER'));
});

// Gate integrity: the agreement check must be able to fail. A monitor that
// never sees trace events must disagree with its predicate somewhere.
const blind = (m) => ({ ...m, step: (M, item) =>
  (item.s === 'event' ? M : m.step(M, item)) });
const blindAccepts = (m, h) => runMonitor(m, streamOf(h), 'blind') === null;
['S7', 'S8.P2', 'S12'].forEach((id) => {
  const m = blind(monitors.find((x) => x.id === id));
  const disagree = DECODED.filter(([, h]) =>
    (byId.get(id).check(h) === null) !== blindAccepts(m, h));
  report(disagree.length > 0, `a blind ${id} monitor is caught`);
  console.log(`blind ${id} monitor disagrees on ${disagree.length} histories`);
});

// Review mxuuxod1-uk8nkt F8: S6's sets of journal indices stay sorted and
// hold each index once, at every step (ruling 9's canonical order).
const ascending = (xs) => xs.every((v, k) => k === 0 || xs[k - 1] < v);
const s6 = monitors.find((m) => m.id === 'S6');
const s6Step = (acc, item) => {
  const M = s6.step(acc.M, item);
  const ok = !M.a || (ascending(M.a.issued6) && ascending(M.a.named6));
  return { M, ok: acc.ok && ok };
};
const s6Sorted = ([, h]) =>
  streamOf(h).reduce(s6Step, { M: s6.init(), ok: true }).ok;
report(DECODED.every(s6Sorted), 'S6 keeps its index sets sorted and unique');

// Review mxw08leq-tyoks6 F4: the release sets S7 keeps in its turn records
// and P8 in its late-issue records stay sorted, at every step (ruling 9),
// so that equal sets serialize alike. Each pick gives a monitor's sets.
const relSets = {
  S7: (a) => [a.rel ?? [], ...(a.t7 ?? []).map((r) => r.rel)],
  'S8.P8': (a) => [a.rel ?? [], ...(a.lateIssues ?? []).map((r) => r.rel)],
};
const setsStep = (m, pick) => (acc, item) => {
  const M = m.step(acc.M, item);
  const ok = !M.a || pick(M.a).every(ascending);
  return { M, ok: acc.ok && ok };
};
const relSorted = (id) => {
  const m = monitors.find((x) => x.id === id);
  const sorted = ([, h]) => streamOf(h)
    .reduce(setsStep(m, relSets[id]), { M: m.init(), ok: true }).ok;
  report(DECODED.every(sorted), `${id} keeps its release sets sorted`);
};
Object.keys(relSets).forEach(relSorted);

const rejected = DECODED.reduce((n, [, h]) =>
  n + predicates.filter((p) => p.check(h) !== null).length, 0);
console.log(`${HISTORIES.length} histories x ${monitors.length} monitors:`
  + ` ${compared} verdicts compared, ${rejected} of them rejections`);
console.log('largest serialized state per monitor (bytes):');
[...largest].forEach(([id, size]) => console.log(`  ${id.padEnd(8)} ${size}`));
console.log(failures ? `\n${failures} failure(s)` : '\nall passed');
process.exit(failures ? 1 : 0);
