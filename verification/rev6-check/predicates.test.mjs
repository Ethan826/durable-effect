// Self-test for predicates.mjs. Run: node predicates.test.mjs
// For every predicate: at least one hand-built history it accepts and one
// minimal counterexample it rejects. Every valid base history is also run
// through every predicate, so a predicate that rejects a correct history
// fails here. Exits non-zero on any failure.

import { readFileSync } from 'node:fs';
import { pathToFileURL } from 'node:url';
import { predicates, pairPredicates, boundaries } from './predicates.mjs';
import * as predicatesModule from './predicates.mjs';
import { monitors } from './monitors.mjs';
import { historyFailure } from './hschema.mjs';
import { streamOf } from './hschema.swaps.mjs';
import { sweepS2 } from './s2.sweep.mjs';

// ------------------------------------------------------------ builders

const J = (...entries) => entries.map((e, idx) => ({ ...e, idx }));
const C = (c, op, extra = {}) => ({ e: 'cmd', cmd: { c, op, ...extra } });
const S = () => C('run', 'sample');
const N = (of, value) => ({ e: 'notif', of, value });
const ok = (v = null) => ({ ok: v });
const X = () => ({ e: 'cancel' });
const O = (kind) => ({ e: 'output', outcome: { kind } });
const CC = (target, by) => ({ e: 'cmd', cmd: { c: 'cancelCall', target, by } });

// The recorded causes (HISTORY.md, "Why each event happened"). Every field
// in every hand-built history below is written by hand from the contract's
// rules; no helper fills one in from an event's position.
const byF = (turn) => ({ by: 'fiber', turn });
const byS = (turn) => ({ by: 'sample', turn });
const byId = (entryIdx) => ({ by: 'id', entryIdx });
const byR = (turn) => ({ by: 'release', turn });
const byD = (run) => ({ by: 'deadline', run });
const byL = (prev) => ({ by: 'link', prev });
// Adds a field only when it is given, so a fixture can leave one out.
const withField = (e, key, value) =>
  (value === undefined ? e : { ...e, [key]: value });

const issue = (cmdIdx, fiber = 'f0', cause = undefined) =>
  withField({ t: 'issue', fiber, cmdIdx }, 'cause', cause);

const T = {
  turn: (cause, entryIdx) =>
    (entryIdx === undefined ? { t: 'turn', cause } : { t: 'turn', cause, entryIdx }),
  release: (op, cause, turn, fiber = 'f0') =>
    withField({ t: 'release', fiber, op, cause }, 'turn', turn),
  wrapper: (op, cmdIdx) => ({ t: 'wrapper', op, cmdIdx }),
  enter: (op, cmdIdx) => ({ t: 'enter', op, cmdIdx }),
  refuse: (op, cmdIdx) => ({ t: 'refuse', op, cmdIdx }),
  done: (op, cmdIdx, outcome) => ({ t: 'done', op, cmdIdx, outcome }),
  settle: (op, cmdIdx, outcome) => ({ t: 'settle', op, cmdIdx, outcome }),
  propose: (op, cmdIdx, outcome) => ({ t: 'propose', op, cmdIdx, outcome }),
  issue,
  // Handler code of `fiber` started the operation in turn `turn`.
  fi: (cmdIdx, turn, fiber = 'f0') => issue(cmdIdx, fiber, byF(turn)),
  // A turn's own clock sample.
  si: (cmdIdx, turn) => issue(cmdIdx, null, byS(turn)),
  // Owed when the race consumed id entry `entryIdx`: the executor's cancel
  // (fiber null) or an attach for the send's fiber.
  ii: (cmdIdx, entryIdx, fiber = null) => issue(cmdIdx, fiber, byId(entryIdx)),
  // The executor's cancel owed by a release in turn `turn`.
  ri: (cmdIdx, turn) => issue(cmdIdx, null, byR(turn)),
  // The deadline sleep of the run issued as command `run`.
  di: (cmdIdx, run, fiber = 'f0') => issue(cmdIdx, fiber, byD(run)),
  // The next link of a sleep, after link `prev` completed.
  li: (cmdIdx, prev, fiber = 'f0') => issue(cmdIdx, fiber, byL(prev)),
  sdkIssue: (cmdIdx, target, signalIdx) => ({ t: 'sdkIssue', cmdIdx,
    cmd: { c: 'cancelCall', target, by: 'sdk' }, signalIdx }),
  consume: (entryIdx) => ({ t: 'consume', entryIdx }),
  sample: (cmdIdx, reading, trueTime = reading) =>
    ({ t: 'sample', cmdIdx, reading, trueTime }),
  deliver: (op, value, turn, fiber = 'f0') =>
    withField({ t: 'deliver', fiber, op, value }, 'turn', turn),
  interrupt: (fiber, cause, turn) =>
    withField({ t: 'interrupt', fiber, cause }, 'turn', turn),
  abort: (op, cause) => ({ t: 'abort', op, cause }),
  clock: (L, fiber = 'f0') => ({ t: 'clock', fiber, L }),
  draw: (value, fiber = 'f0') => ({ t: 'draw', fiber, value }),
  violation: (kind) => ({ t: 'violation', kind }),
  freeze: () => ({ t: 'freeze' }),
  warn: (which, runs, tick = 0) => ({ t: 'warn', which, runs, tick }),
  exit: (kind) => ({ t: 'rootExit', outcome: { kind } }),
};

// The first turn: its sample command at sIdx, its result at nIdx.
const first = (sIdx = 0, nIdx = 1, reading = 0, tt = reading) => [
  T.turn('first'), T.si(sIdx, 'first'), T.consume(nIdx),
  T.sample(sIdx, reading, tt)];
// A journal turn's opening for the cause at journal index `cause`: turn, its
// sample issued and applied.
const jturn = (cause, sIdx, nIdx, reading, tt = reading) => [
  T.turn('journal', cause), T.si(sIdx, cause), T.consume(nIdx),
  T.sample(sIdx, reading, tt)];
// Closing's own local turn (HISTORY.md, Terms, "Closing").
const LOCAL = () => T.turn('local');

const eff = (op, settled, o = {}) => ({
  op, attempt: o.attempt ?? 0, entered: 'entered' in o ? o.entered : true,
  signalAbortedAtEntry: o.abortedAtEntry ?? false, settled,
});

const att = (o) => ({
  n: 0, journalIn: [], effects: [], ...o,
  end: o.end ?? { kind: 'output', at: o.trace.length - 1 },
});
const hist = (program, attempts, outcome = null, children = []) =>
  ({ program, attempts, outcome: outcome && { kind: outcome }, children });
const prog = (f0, f1 = null, daemon = false) => ({
  fibers: [{ id: 'f0', daemon: false, body: f0 },
    ...(f1 ? [{ id: 'f1', daemon, body: f1 }] : [])],
});
const edit = (h, change) => { const c = structuredClone(h); change(c); return c; };
const ret = { s: 'return' };

// ------------------------------------------------------- valid bases

// One run, awaited, then a clock read.
const RUN = hist(
  prog([{ s: 'run', op: 'r1', behaviour: 'ok' }, { s: 'await', op: 'r1' },
    { s: 'clock' }, ret]),
  [att({
    journalOut: J(S(), N(0, ok(0)), C('run', 'r1'), N(2, ok('v')), S(),
      N(4, ok(1)), O('success')),
    trace: [...first(), T.fi(2, 'first'), T.consume(3), ...jturn(3, 4, 5, 1),
      T.deliver('r1', ok('v'), 3), T.clock(1), T.exit('success'), LOCAL()],
    effects: [eff('r1', 'ok')],
  })], 'success');

// Two runs whose results both arrive before the first is delivered.
const TWO_RUNS = hist(
  prog([{ s: 'run', op: 'r1', behaviour: 'ok' },
    { s: 'run', op: 'r2', behaviour: 'ok' },
    { s: 'await', op: 'r1' }, { s: 'await', op: 'r2' }, ret]),
  [att({
    journalOut: J(S(), N(0, ok(0)), C('run', 'r1'), C('run', 'r2'),
      N(2, ok('a')), N(3, ok('b')), S(), N(6, ok(1)), S(), N(8, ok(2)),
      O('success')),
    trace: [...first(), T.fi(2, 'first'), T.fi(3, 'first'), T.consume(4),
      T.turn('journal', 4), T.si(6, 4), T.consume(5), T.consume(7),
      T.sample(6, 1), T.deliver('r1', ok('a'), 4),
      ...jturn(5, 8, 9, 2), T.deliver('r2', ok('b'), 5), T.exit('success'),
      LOCAL()],
    effects: [eff('r1', 'ok'), eff('r2', 'ok')],
  })], 'success');

// A crash after the run's closure settled but before its result was
// journaled, then a replay that runs it again.
const CRASH_PROGRAM = prog([{ s: 'draw' }, { s: 'run', op: 'r1', behaviour: 'ok' },
  { s: 'await', op: 'r1' }, ret]);
const CRASH_J0 = J(S(), N(0, ok(0)), C('run', 'r1'));
const CRASH_J1 = J(S(), N(0, ok(0)), C('run', 'r1'), N(2, ok('v')), S(),
  N(4, ok(5)), O('success'));
const CRASH_T1 = [...first(), T.draw(7), T.fi(2, 'first'), T.consume(3),
  ...jturn(3, 4, 5, 5), T.deliver('r1', ok('v'), 3), T.exit('success'),
  LOCAL()];
const CRASH = hist(CRASH_PROGRAM, [
  att({ journalOut: CRASH_J0,
    trace: [...first(), T.draw(7), T.fi(2, 'first')],
    effects: [eff('r1', 'ok')], end: { kind: 'crashed', at: 5 } }),
  att({ n: 1, journalIn: CRASH_J0, journalOut: CRASH_J1, trace: CRASH_T1,
    effects: [eff('r1', 'ok', { attempt: 1 })] }),
], 'success');

// The same program run live once, with the same inputs.
const LIVE = hist(CRASH_PROGRAM, [att({ journalOut: CRASH_J1, trace: CRASH_T1,
  effects: [eff('r1', 'ok')] })], 'success');

// The replayed run's result delivered, then the root returns.
const REPLAY_RUN_T = [...first(), T.fi(2, 'first'), T.consume(3),
  ...jturn(3, 4, 5, 5), T.deliver('r1', ok('v'), 3), T.exit('success'),
  LOCAL()];

// Restate's abort timeout during a run that honours its signal. No check
// reads the events after the cut (end.at), but H0 decodes them (de-21), so
// they carry every field the format lists.
const ENDED = hist(
  prog([{ s: 'run', op: 'r1', behaviour: 'honour' },
    { s: 'await', op: 'r1' }, ret]),
  [att({ journalOut: CRASH_J0,
    trace: [...first(), T.fi(2, 'first'), T.abort('r1', 'ended'),
      T.interrupt('f0', 'closing', 'local')],
    effects: [eff('r1', 'aborted')], end: { kind: 'ended', at: 4 } }),
  att({ n: 1, journalIn: CRASH_J0, journalOut: CRASH_J1,
    trace: REPLAY_RUN_T, effects: [eff('r1', 'ok', { attempt: 1 })] }),
  ], 'success');

// A retryable closure failure: freeze, retry, success.
const FREEZE = hist(
  prog([{ s: 'run', op: 'r1', behaviour: 'retryable' }, { s: 'await', op: 'r1' }, ret]),
  [att({ journalOut: CRASH_J0,
    trace: [...first(), T.fi(2, 'first'), T.freeze()],
    effects: [eff('r1', 'retryable')], end: { kind: 'retry', at: 5 } }),
  att({ n: 1, journalIn: CRASH_J0, journalOut: CRASH_J1,
    trace: REPLAY_RUN_T, effects: [eff('r1', 'ok', { attempt: 1 })] }),
  ], 'success');

// A cancel signal is journaled while the retryable run's attempt is frozen;
// the SDK observes it and cancels the call c1. The sdkIssue right after the
// freeze is the SDK's action, not the executor's, so S6 and S16b accept it.
// The history ends with that attempt.
const FROZEN_SDK_PROGRAM = prog([{ s: 'call', op: 'c1', result: 'ok' },
  { s: 'run', op: 'r1', behaviour: 'retryable' }, { s: 'await', op: 'r1' },
  ret]);
const FROZEN_SDK_J0 = J(S(), N(0, ok(0)), C('call', 'c1'), C('run', 'r1'),
  X(), CC(2, 'sdk'));
const FROZEN_SDK = hist(FROZEN_SDK_PROGRAM, [
  att({ journalOut: FROZEN_SDK_J0,
    trace: [...first(), T.fi(2, 'first'), T.fi(3, 'first'), T.freeze(),
      T.consume(4), T.sdkIssue(5, 2, 4)],
    effects: [eff('r1', 'retryable')], end: { kind: 'retry', at: 8 } }),
], null, [{ key: null, viaCmd: 2, attempt: 0, kind: 'call', ran: 0,
  cancelled: true, killed: false }]);

// As FROZEN_SDK, but r1 settles retryably first and the SDK's sdkIssue comes
// between that settle and the freeze, where S16b allows it (M8 prefix).
const FROZEN_SDK_PREFIX = edit(FROZEN_SDK, (h) => {
  const a = h.attempts[0];
  a.trace = [...first(), T.fi(2, 'first'), T.fi(3, 'first'), T.wrapper('r1', 3),
    T.enter('r1', 3), T.settle('r1', 3, 'retryable'), T.consume(4),
    T.sdkIssue(5, 2, 4), T.freeze(), T.propose('r1', 3, 'retryable')];
  a.end.at = a.trace.length - 1;
});

// A call whose child answers 409; the root fails terminally.
const CALL409 = hist(
  prog([{ s: 'call', op: 'c1', result: 'terminal' }, { s: 'await', op: 'c1' },
    { s: 'fail', kind: 'terminal' }]),
  [att({
    journalOut: J(S(), N(0, ok(0)), C('call', 'c1'), N(2, { invocationId: 'k1' }),
      N(2, { terminal: '409' }), S(), N(5, ok(1)), O('terminal')),
    trace: [...first(), T.fi(2, 'first'), T.consume(3), T.consume(4),
      ...jturn(4, 5, 6, 1), T.deliver('c1', { terminal: '409' }, 4),
      T.exit('terminal'), LOCAL()],
  })], 'terminal',
  [{ key: null, viaCmd: 2, attempt: 0, kind: 'call', ran: 1, cancelled: false, killed: false }]);

// The root returns while a forked daemon awaits a call: closing interrupts
// the daemon in its local turn, waits for the call's id and cancels it.
const CLOSING_PROGRAM = (daemon) => prog([{ s: 'fork', fiber: 'f1' }, ret],
  [{ s: 'call', op: 'c1', result: 'ok' }, { s: 'await', op: 'c1' }], daemon);
const CLOSING_J = J(S(), N(0, ok(0)), C('call', 'c1'),
  N(2, { invocationId: 'k1' }), CC(2, 'executor'), O('success'));
const CLOSING_CHILD = [{ key: null, viaCmd: 2, attempt: 0, kind: 'call',
  ran: 1, cancelled: true, killed: false }];
const CLOSING = hist(CLOSING_PROGRAM(true), [att({ journalOut: CLOSING_J,
  trace: [...first(), T.fi(2, 'first', 'f1'), T.exit('success'), LOCAL(),
    T.interrupt('f1', 'closing', 'local'),
    T.release('c1', 'interrupt', 'local', 'f1'), T.consume(3), T.ii(4, 3)],
})], 'success', CLOSING_CHILD);

// A cancellation while the root sleeps inside `ensuring`; the finalizer's
// call is a send under key <invocation id>:3, attached, and delivered.
const CANCEL_PROGRAM = prog([{ s: 'ensuring',
  body: [{ s: 'sleep', op: 's1', ms: 2 }, { s: 'await', op: 's1' }],
  finalizer: [{ s: 'call', op: 'c1', result: 'ok' }, { s: 'await', op: 'c1' }] }, ret]);
const KEY = 'inv-1:3';
const COMP_CHILD = [{ key: KEY, viaCmd: 6, attempt: 0, kind: 'send', ran: 1,
  cancelled: false, killed: false }];
const CANCEL_HEAD_J = [S(), N(0, ok(0)), C('sleep', 's1', { ms: 2 }), X(), S(),
  N(4, ok(1)), C('send', 'c1', { key: KEY }), N(6, { invocationId: 'k1' }),
  C('attach', 'c1', { target: KEY })];
// K1 (turn 3) interrupts the root, which releases s1; the finalizer issues
// the compensation send, and the attach its id owes follows the id.
const CANCEL_HEAD_T = [...first(), T.fi(2, 'first'), T.consume(3),
  ...jturn(3, 4, 5, 1), T.interrupt('f0', 'cancel', 3),
  T.release('s1', 'interrupt', 3), T.fi(6, 3), T.consume(7),
  T.ii(8, 7, 'f0')];
const CANCEL = hist(CANCEL_PROGRAM, [att({
  journalOut: J(...CANCEL_HEAD_J, N(8, ok('done')), S(), N(10, ok(2)), O('cancelled')),
  trace: [...CANCEL_HEAD_T, T.consume(9), ...jturn(9, 10, 11, 2),
    T.deliver('c1', ok('done'), 9), T.exit('cancelled'), LOCAL()],
})], 'cancelled', COMP_CHILD);

// As CANCEL, with a second cancel signal while the root unwinds.
const TWO_CANCEL = hist(CANCEL_PROGRAM, [att({
  journalOut: J(...CANCEL_HEAD_J, X(), N(8, ok('done')), S(), N(11, ok(2)), S(),
    N(13, ok(3)), O('cancelled')),
  trace: [...CANCEL_HEAD_T, T.consume(9), T.turn('journal', 9), T.si(11, 9),
    T.consume(10), T.consume(12), T.sample(11, 2), ...jturn(10, 13, 14, 3),
    T.deliver('c1', ok('done'), 10), T.exit('cancelled'), LOCAL()],
})], 'cancelled', COMP_CHILD);

// A cancel signal journaled after a buffered result, consumed while that
// result's turn waits for its sample.
const ORDER_PROGRAM = prog([{ s: 'run', op: 'r1', behaviour: 'ok' },
  { s: 'await', op: 'r1' }, { s: 'sleep', op: 's1', ms: 2 }, { s: 'await', op: 's1' }, ret]);
const ORDER = hist(ORDER_PROGRAM, [att({
  journalOut: J(S(), N(0, ok(0)), C('run', 'r1'), N(2, ok('v')), X(), S(),
    N(5, ok(1)), C('sleep', 's1', { ms: 2 }), S(), N(8, ok(1)), O('cancelled')),
  trace: [...first(), T.fi(2, 'first'), T.consume(3), T.turn('journal', 3),
    T.si(5, 3), T.consume(4), T.consume(6), T.sample(5, 1),
    T.deliver('r1', ok('v'), 3), T.fi(7, 3), ...jturn(4, 8, 9, 1),
    T.interrupt('f0', 'cancel', 4), T.release('s1', 'interrupt', 4),
    T.exit('cancelled'), LOCAL()],
  effects: [eff('r1', 'ok')],
})], 'cancelled');

// A run with a 1-tick deadline that fires first; the run honours the abort.
const DEADLINE_PROGRAM = prog([{ s: 'run', op: 'r1', behaviour: 'honour', deadline: 1 },
  { s: 'await', op: 'r1' }, { s: 'fail', kind: 'terminal' }]);
const DEADLINE_J = J(S(), N(0, ok(0)), C('run', 'r1'), C('sleep', 'deadline', { ms: 1 }),
  N(3, ok()), N(2, { terminal: 'aborted' }), S(), N(6, ok(2)), O('terminal'));
const DEADLINE_T = [...first(), T.fi(2, 'first'), T.di(3, 2), T.consume(4),
  T.abort('r1', 'deadline'), T.consume(5), ...jturn(5, 6, 7, 2),
  T.deliver('r1', { terminal: 'aborted' }, 5), T.exit('terminal'), LOCAL()];
const DEADLINE = hist(DEADLINE_PROGRAM, [att({ journalOut: DEADLINE_J,
  trace: DEADLINE_T, effects: [eff('r1', 'aborted')] })], 'terminal');

// The deadline fires, then a crash loses the run's result; the replay
// re-aborts and the wrapper refuses to enter the closure.
const REABORT_J0 = DEADLINE_J.slice(0, 5);
const REABORT = hist(DEADLINE_PROGRAM, [
  att({ journalOut: REABORT_J0, trace: DEADLINE_T.slice(0, 8),
    effects: [eff('r1', null)], end: { kind: 'crashed', at: 7 } }),
  att({ n: 1, journalIn: REABORT_J0, journalOut: DEADLINE_J, trace: DEADLINE_T,
    effects: [eff('r1', 'aborted', { attempt: 1, entered: false, abortedAtEntry: true })] }),
], 'terminal');

// A run loses a race to a sleep, is retained and aborted, ignores the abort,
// and closing waits for its result. Warnings name it while it holds closing.
const RETAINED = hist(
  prog([{ s: 'run', op: 'r1', behaviour: 'ignoreOk' }, { s: 'sleep', op: 's1', ms: 1 },
    { s: 'race', ops: ['r1', 's1'] }, ret]),
  [att({
    journalOut: J(S(), N(0, ok(0)), C('run', 'r1'), C('sleep', 's1', { ms: 1 }),
      N(3, ok()), S(), N(5, ok(1)), N(2, ok('late')), O('success')),
    trace: [...first(), T.fi(2, 'first'), T.fi(3, 'first'), T.consume(4),
      ...jturn(4, 5, 6, 1), T.deliver('s1', ok(), 4),
      T.interrupt('f0', 'race', 4), T.release('r1', 'race', 4),
      T.abort('r1', 'interrupt'),
      T.exit('success'), T.warn(1, ['r1'], 3), T.warn(2, ['r1'], 9),
      T.consume(7), LOCAL()],
    effects: [eff('r1', 'ok')],
  })], 'success');

// As RETAINED, but the run's closure had not started: the wrapper refuses it.
const UNSTARTED = edit(RETAINED, (h) => {
  h.attempts[0].journalOut[7].value = { terminal: 'aborted' };
  h.attempts[0].effects = [eff('r1', 'aborted', { entered: false, abortedAtEntry: true })];
  h.attempts[0].trace = h.attempts[0].trace.filter((e) => e.t !== 'warn');
  h.attempts[0].end.at -= 2;
});

// Two 2 ms sleeps issued in one turn at L = 0; host clock stuck at 0 while
// true time advances by 2.
const SLEEPS = hist(
  prog([{ s: 'sleep', op: 's1', ms: 2 }, { s: 'sleep', op: 's2', ms: 2 },
    { s: 'await', op: 's1' }, { s: 'await', op: 's2' }, { s: 'clock' }, ret]),
  [att({
    journalOut: J(S(), N(0, ok(0)), C('sleep', 's1', { ms: 2 }), C('sleep', 's2', { ms: 2 }),
      N(2, ok()), S(), N(3, ok()), N(5, ok(0)), S(), N(8, ok(0)), O('success')),
    trace: [...first(), T.fi(2, 'first'), T.fi(3, 'first'), T.consume(4),
      T.turn('journal', 4), T.si(5, 4), T.consume(6), T.consume(7),
      T.sample(5, 0, 2), T.deliver('s1', ok(), 4),
      ...jturn(6, 8, 9, 0, 2), T.deliver('s2', ok(), 6), T.clock(2),
      T.exit('success'), LOCAL()],
  })], 'success');

// A 3 ms sleep as a chain of links 2 and 1. The first link's completion
// gets a turn that delivers nothing and issues the next link.
const CHAIN = hist(
  prog([{ s: 'sleep', op: 's1', ms: 3 }, { s: 'await', op: 's1' }, { s: 'clock' }, ret]),
  [att({
    journalOut: J(S(), N(0, ok(0)), C('sleep', 's1', { ms: 2 }), N(2, ok()), S(),
      N(4, ok(2)), C('sleep', 's1', { ms: 1 }), N(6, ok()), S(), N(8, ok(3)), O('success')),
    trace: [...first(), T.fi(2, 'first'), T.consume(3), ...jturn(3, 4, 5, 2),
      T.li(6, 2), T.consume(7), ...jturn(7, 8, 9, 3),
      T.deliver('s1', ok(), 7), T.clock(3), T.exit('success'), LOCAL()],
  })], 'success');

// A run wins a race against a 2 ms sleep; the released sleep adds nothing.
const RACE_SLEEP = hist(
  prog([{ s: 'run', op: 'r1', behaviour: 'ok' }, { s: 'sleep', op: 's1', ms: 2 },
    { s: 'race', ops: ['r1', 's1'] }, { s: 'clock' }, ret]),
  [att({
    journalOut: J(S(), N(0, ok(0)), C('run', 'r1'), C('sleep', 's1', { ms: 2 }),
      N(2, ok('v')), S(), N(5, ok(0)), O('success')),
    trace: [...first(), T.fi(2, 'first'), T.fi(3, 'first'), T.consume(4),
      ...jturn(4, 5, 6, 0), T.deliver('r1', ok('v'), 4),
      T.interrupt('f0', 'race', 4), T.release('s1', 'race', 4),
      T.clock(0), T.exit('success'), LOCAL()],
    effects: [eff('r1', 'ok')],
  })], 'success');

// Suspension while a sleep is pending, after a run's result was journaled.
const SUSP = hist(
  prog([{ s: 'run', op: 'r1', behaviour: 'ok' }, { s: 'await', op: 'r1' },
    { s: 'sleep', op: 's1', ms: 2 }, { s: 'await', op: 's1' }, ret]),
  [att({
    journalOut: J(S(), N(0, ok(0)), C('run', 'r1'), N(2, ok('v')), S(), N(4, ok(1)),
      C('sleep', 's1', { ms: 2 })),
    trace: [...first(), T.fi(2, 'first'), T.consume(3), ...jturn(3, 4, 5, 1),
      T.deliver('r1', ok('v'), 3), T.fi(6, 3)],
    effects: [eff('r1', 'ok')], end: { kind: 'suspended', at: 11 },
  })]);

// A kill during a run.
const KILLED = hist(RUN.program, [att({ journalOut: J(S(), N(0, ok(0)), C('run', 'r1')),
  trace: [...first(), T.fi(2, 'first')], effects: [eff('r1', null)],
  end: { kind: 'killed', at: 4 } })]);

// A root blocked with nothing pending.
const BLOCKED = hist(prog([{ s: 'await', op: 'nothing' }]), [att({
  journalOut: J(S(), N(0, ok(0)), O('defect')),
  trace: [...first(), T.violation('blocked'), T.exit('defect'), LOCAL()],
})], 'defect');

// A cancellation while the root awaits a run inside an uninterruptible
// region: the interruption takes effect only where the region ends, so the
// run is not released, and is delivered after the interrupt.
const UNINT = hist(
  prog([{ s: 'uninterruptible', body: [{ s: 'run', op: 'r1', behaviour: 'ok' },
    { s: 'await', op: 'r1' }] }, ret]),
  [att({
    journalOut: J(S(), N(0, ok(0)), C('run', 'r1'), X(), S(), N(4, ok(1)),
      N(2, ok('v')), S(), N(7, ok(2)), O('cancelled')),
    trace: [...first(), T.fi(2, 'first'), T.consume(3), ...jturn(3, 4, 5, 1),
      T.interrupt('f0', 'cancel', 3), T.consume(6), ...jturn(6, 7, 8, 2),
      T.deliver('r1', ok('v'), 6), T.exit('cancelled'), LOCAL()],
    effects: [eff('r1', 'ok')],
  })], 'cancelled');

// --- histories for the revised format (release, entryIdx, entered: null,
// retryable root exit, mismatch)

// The race loser's result is consumed while the winner's turn waits for its
// sample, then dropped at the head of the queue: no turn, no sample.
const DROP = hist(RACE_SLEEP.program, [att({
  journalOut: J(S(), N(0, ok(0)), C('run', 'r1'), C('sleep', 's1', { ms: 2 }),
    N(2, ok('v')), S(), N(3, ok()), N(5, ok(0)), O('success')),
  trace: [...first(), T.fi(2, 'first'), T.fi(3, 'first'), T.consume(4),
    T.turn('journal', 4), T.si(5, 4), T.consume(6), T.consume(7),
    T.sample(5, 0), T.deliver('r1', ok('v'), 4),
    T.interrupt('f0', 'race', 4), T.release('s1', 'race', 4), T.clock(0),
    T.exit('success'), LOCAL()],
  effects: [eff('r1', 'ok')],
})], 'success');

// A kill while the wrapper still holds the closure at the entry gate.
const HELD = edit(KILLED, (h) => {
  h.attempts[0].effects = [eff('r1', null, { entered: null })];
});

// A kill cuts the first cancel's turn short: before its sample is applied,
// and just after it.
const CUT_BEFORE_SAMPLE = hist(CANCEL_PROGRAM, [att({
  journalOut: J(...CANCEL_HEAD_J.slice(0, 5)),
  trace: [...first(), T.fi(2, 'first'), T.consume(3), T.turn('journal', 3),
    T.si(4, 3)],
  end: { kind: 'killed', at: 7 },
})]);
const CUT_AFTER_SAMPLE = hist(CANCEL_PROGRAM, [att({
  journalOut: J(...CANCEL_HEAD_J.slice(0, 6)),
  trace: [...first(), T.fi(2, 'first'), T.consume(3), ...jturn(3, 4, 5, 1)],
  end: { kind: 'killed', at: 9 },
})]);

// After the crash, the replay rebuilds the deadline and its terminal abort
// is journaled, with no effect entry for the run.
const REABORT_NO_EFFECT = edit(REABORT, (h) => { h.attempts[1].effects = []; });

// The root fails retryably: the attempt ends "retry" with no Output.
const RETRY_ROOT = hist(prog([{ s: 'fail', kind: 'retryable' }]), [att({
  journalOut: J(S(), N(0, ok(0))),
  trace: [...first(), T.exit('retryable')],
  end: { kind: 'retry', at: 4 },
})]);

// --- exit releases: an unawaited operation is a forked child of its fiber,
// interrupted when that fiber completes.

// The root returns with an unawaited run: its body's end releases the run
// (cause exit) before the exit is reported (Terms, "Releases"); the run is
// aborted and retained, and Output waits for its result.
const EXIT_RUN = hist(prog([{ s: 'run', op: 'r1', behaviour: 'ignoreOk' }, ret]), [att({
  journalOut: J(S(), N(0, ok(0)), C('run', 'r1'), N(2, ok('late')), O('success')),
  trace: [...first(), T.fi(2, 'first'), T.release('r1', 'exit', 'first'),
    T.abort('r1', 'interrupt'), T.exit('success'), T.consume(3), LOCAL()],
  effects: [eff('r1', 'ok')],
})], 'success');

// The root returns with an unawaited call: closing waits for its id and
// cancels it.
const EXIT_CALL = hist(prog([{ s: 'call', op: 'c1', result: 'ok' }, ret]), [att({
  journalOut: J(S(), N(0, ok(0)), C('call', 'c1'), N(2, { invocationId: 'k1' }),
    CC(2, 'executor'), O('success')),
  trace: [...first(), T.fi(2, 'first'), T.release('c1', 'exit', 'first'),
    T.exit('success'), T.consume(3), T.ii(4, 3), LOCAL()],
})], 'success',
[{ key: null, viaCmd: 2, attempt: 0, kind: 'call', ran: 1, cancelled: true, killed: false }]);

// The exit abort, then a crash; the replay rebuilds it and refuses the run.
const EXIT_J0 = J(S(), N(0, ok(0)), C('run', 'r1'));
const EXIT_T = [...first(), T.fi(2, 'first'), T.release('r1', 'exit', 'first'),
  T.abort('r1', 'interrupt'), T.exit('success')];
const EXIT_REABORT = hist(EXIT_RUN.program, [
  att({ journalOut: EXIT_J0, trace: EXIT_T, effects: [eff('r1', null)],
    end: { kind: 'crashed', at: 7 } }),
  att({ n: 1, journalIn: EXIT_J0,
    journalOut: J(...EXIT_J0, N(2, { terminal: 'aborted' }), O('success')),
    trace: [...EXIT_T, T.consume(3), LOCAL()],
    effects: [eff('r1', 'aborted', { attempt: 1, entered: false, abortedAtEntry: true })] }),
], 'success');

// Closing interrupts a forked daemon's run in its local turn, then a crash;
// the replay reaches the same exit, re-aborts the run and refuses it.
const CLOSE_J0 = J(S(), N(0, ok(0)), C('run', 'r1'));
const CLOSE_T = [...first(), T.fi(2, 'first', 'f1'), T.exit('success'),
  LOCAL(), T.interrupt('f1', 'closing', 'local'),
  T.release('r1', 'interrupt', 'local', 'f1'), T.abort('r1', 'interrupt')];
const CLOSE_REABORT = hist(prog([{ s: 'fork', fiber: 'f1' }, ret],
  [{ s: 'run', op: 'r1', behaviour: 'ignoreOk' }, { s: 'await', op: 'r1' }],
  true), [
  att({ journalOut: CLOSE_J0, trace: CLOSE_T, effects: [eff('r1', null)],
    end: { kind: 'crashed', at: 9 } }),
  att({ n: 1, journalIn: CLOSE_J0,
    journalOut: J(...CLOSE_J0, N(2, { terminal: 'aborted' }), O('success')),
    trace: [...CLOSE_T, T.consume(3)],
    effects: [eff('r1', 'aborted', { attempt: 1, entered: false, abortedAtEntry: true })] }),
], 'success');

// --- closure lifecycle events

// Inserts events at a trace position and keeps end.at on the last event.
const withEvents = (h, pos, events, a = 0) => edit(h, (c) => {
  const at = c.attempts[a];
  at.trace.splice(pos, 0, ...events);
  at.end.at += events.length;
});

// Both runs enter before any cause is consumed (gate passes).
const GATE_OK = withEvents(TWO_RUNS, 6, [T.wrapper('r1', 2), T.enter('r1', 2),
  T.wrapper('r2', 3), T.enter('r2', 3), T.settle('r1', 2, 'ok'), T.propose('r1', 2, 'ok'),
  T.settle('r2', 3, 'ok'), T.propose('r2', 3, 'ok')]);
// r2's closure enters after r1's result is consumed and before r1's turn
// has applied its sample and delivered it.
const GATE_BAD = edit(withEvents(TWO_RUNS, 6, [T.wrapper('r1', 2), T.enter('r1', 2),
  T.settle('r1', 2, 'ok'), T.propose('r1', 2, 'ok'), T.wrapper('r2', 3)]), (h) => {
  const a = h.attempts[0];
  a.trace.splice(12, 0, T.enter('r2', 3), T.settle('r2', 3, 'ok'), T.propose('r2', 3, 'ok'));
  a.end.at += 3;
});

// The cancellation's turn's sample passes the gate at once, although a
// cancel signal is consumed right after (ORDER's second turn).
const SAMPLE_OK = withEvents(ORDER, 8, [T.wrapper('sample:5', 5), T.enter('sample:5', 5)]);
// The sample's closure waits while the race consumes the cancel signal.
const SAMPLE_WAIT = edit(withEvents(ORDER, 8, [T.wrapper('sample:5', 5)]), (h) => {
  h.attempts[0].trace.splice(10, 0, T.enter('sample:5', 5));
  h.attempts[0].end.at += 1;
});
// The attempt writes output with a sample's wrapper still held.
const SAMPLE_HELD = withEvents(RUN, 8, [T.wrapper('sample:4', 4)]);

// Two runs: r1 succeeds, r2 fails retryably; freeze, r1's success is proposed
// before r2's retryable failure, and the attempt is retried.
const RETRY2 = hist(
  prog([{ s: 'run', op: 'r1', behaviour: 'ok' }, { s: 'run', op: 'r2', behaviour: 'retryable' },
    { s: 'await', op: 'r1' }, { s: 'await', op: 'r2' }, ret]),
  [att({
    journalOut: J(S(), N(0, ok(0)), C('run', 'r1'), C('run', 'r2')),
    trace: [...first(), T.fi(2, 'first'), T.fi(3, 'first'), T.wrapper('r1', 2),
      T.enter('r1', 2), T.wrapper('r2', 3), T.enter('r2', 3),
      T.settle('r1', 2, 'ok'),
      T.settle('r2', 3, 'retryable'), T.freeze(), T.propose('r1', 2, 'ok'),
      T.propose('r2', 3, 'retryable')],
    effects: [eff('r1', 'ok'), eff('r2', 'retryable')],
    end: { kind: 'retry', at: 14 },
  })]);
const RETRY_NO_FREEZE = edit(RETRY2, (h) => {
  const a = h.attempts[0];
  a.trace = a.trace.filter((e) => e.t !== 'freeze');
  a.end.at -= 1;
});
const RETRY_ENTERS = withEvents(RETRY2, 12, [T.wrapper('r3', 4), T.enter('r3', 4)]);
const RETRY_BAD_ORDER = edit(RETRY2, (h) => {
  const t = h.attempts[0].trace;
  [t[13], t[14]] = [t[14], t[13]];
});
const RETRY_DELIVERS = withEvents(RETRY2, 12,
  [T.deliver('r1', ok('a'), 'first')]);
const RETRY_EARLY_FREEZE = edit(RETRY2, (h) => {
  const t = h.attempts[0].trace;
  [t[11], t[12]] = [t[12], t[11]];
});

// --- fixes after the first model run

// The live attempt runs r1's closure and crashes after its result is
// journaled; the replay never asks for the closure again. Lifecycle events
// differ between the two, which S1 must not compare.
const LIFE_REPLAY = hist(CRASH_PROGRAM, [
  att({ journalOut: CRASH_J1.slice(0, 4),
    trace: [...first(), T.draw(7), T.fi(2, 'first'), T.wrapper('r1', 2),
      T.enter('r1', 2), T.done('r1', 2, 'ok'), T.settle('r1', 2, 'ok'),
      T.propose('r1', 2, 'ok'), T.consume(3)],
    effects: [eff('r1', 'ok')], end: { kind: 'crashed', at: 11 } }),
  att({ n: 1, journalIn: CRASH_J1.slice(0, 4), journalOut: CRASH_J1, trace: CRASH_T1 }),
], 'success');

// r2 fails retryably first; r1's success settles during the freeze and is
// proposed before the retryable failure.
const RETRY_LATE_OK = edit(RETRY2, (h) => {
  const a = h.attempts[0];
  a.trace = [...first(), T.fi(2, 'first'), T.fi(3, 'first'), T.wrapper('r1', 2),
    T.enter('r1', 2), T.wrapper('r2', 3), T.enter('r2', 3),
    T.settle('r2', 3, 'retryable'), T.freeze(),
    T.settle('r1', 2, 'ok'), T.propose('r1', 2, 'ok'), T.propose('r2', 3, 'retryable')];
  a.end.at = a.trace.length - 1;
});
const RETRY_LATE_BAD = edit(RETRY_LATE_OK, (h) => {
  const t = h.attempts[0].trace;
  [t[13], t[14]] = [t[14], t[13]];
});

// A kill after a sample's closure was entered, and one with the sample's
// wrapper still held.
const SAMPLE_KILLED_OK = hist(RUN.program, [att({ journalOut: J(S()),
  trace: [T.turn('first'), T.si(0, 'first'), T.wrapper('sample:0', 0),
    T.enter('sample:0', 0)],
  end: { kind: 'killed', at: 3 } })]);
const SAMPLE_KILLED_HELD = edit(SAMPLE_KILLED_OK, (h) => {
  h.attempts[0].trace.pop();
  h.attempts[0].end.at = 2;
});

// r1's closure completes and the executor learns of it at once; and one
// where the settlement waits past the next turn's command.
const DONE_OK = withEvents(RUN, 5, [T.wrapper('r1', 2), T.enter('r1', 2),
  T.done('r1', 2, 'ok'), T.settle('r1', 2, 'ok'), T.propose('r1', 2, 'ok')]);
const DONE_HELD = withEvents(withEvents(RUN, 5, [T.wrapper('r1', 2), T.enter('r1', 2),
  T.done('r1', 2, 'ok')]), 11, [T.settle('r1', 2, 'ok'), T.propose('r1', 2, 'ok')]);

// Two runs fail retryably: r1 completes first, but the executor freezes on
// r2's settlement.
const TWO_RETRY = hist(
  prog([{ s: 'run', op: 'r1', behaviour: 'retryable' }, { s: 'run', op: 'r2', behaviour: 'retryable' },
    { s: 'await', op: 'r1' }, { s: 'await', op: 'r2' }, ret]),
  [att({
    journalOut: J(S(), N(0, ok(0)), C('run', 'r1'), C('run', 'r2')),
    trace: [...first(), T.fi(2, 'first'), T.fi(3, 'first'), T.wrapper('r1', 2),
      T.enter('r1', 2), T.wrapper('r2', 3), T.enter('r2', 3),
      T.done('r1', 2, 'retryable'),
      T.settle('r1', 2, 'retryable'), T.freeze(), T.done('r2', 3, 'retryable'),
      T.settle('r2', 3, 'retryable'), T.propose('r1', 2, 'retryable'),
      T.propose('r2', 3, 'retryable')],
    effects: [eff('r1', 'retryable'), eff('r2', 'retryable')],
  })]);
TWO_RETRY.attempts[0].end = { kind: 'retry', at: TWO_RETRY.attempts[0].trace.length - 1 };
const TWO_RETRY_BAD = edit(TWO_RETRY, (h) => {
  h.attempts[0].trace = [...first(), T.fi(2, 'first'), T.fi(3, 'first'),
    T.wrapper('r1', 2), T.enter('r1', 2),
    T.wrapper('r2', 3), T.enter('r2', 3), T.done('r1', 2, 'retryable'),
    T.done('r2', 3, 'retryable'), T.settle('r2', 3, 'retryable'), T.freeze(),
    T.settle('r1', 2, 'retryable'), T.propose('r1', 2, 'retryable'),
    T.propose('r2', 3, 'retryable')];
});

// --- fixes after the first exhaustive runs

// The root returns with r1 running; r1 completes inside that turn, and the
// executor learns of it once the turn's synchronous work (release, abort,
// exit) is done. One with a closing turn between the done and its settle.
const DONE_SAME_TURN = edit(EXIT_RUN, (h) => {
  const a = h.attempts[0];
  a.trace = [...first(), T.fi(2, 'first'), T.wrapper('r1', 2), T.enter('r1', 2),
    T.done('r1', 2, 'ok'), T.release('r1', 'exit', 'first'),
    T.abort('r1', 'interrupt'), T.exit('success'),
    T.settle('r1', 2, 'ok'), T.propose('r1', 2, 'ok'), T.consume(3), LOCAL()];
  a.end.at = a.trace.length - 1;
});
const DONE_NEXT_TURN = withEvents(DONE_SAME_TURN, 8, [T.turn('local')]);

// Two cancel signals journaled while attempt 0 had crashed; the replay
// observes the first, and the SDK's cancel of c1 lands after the second
// signal's entry. One where the SDK cancels c1 again on the second signal.
const RECANCEL_PROGRAM = prog([{ s: 'call', op: 'c1', result: 'ok' }, { s: 'await', op: 'c1' },
  { s: 'sleep', op: 's1', ms: 2 }, { s: 'await', op: 's1' }, ret]);
const RECANCEL_J0 = J(S(), N(0, ok(0)), C('call', 'c1'), N(2, { invocationId: 'k1' }),
  N(2, ok('r')), S(), N(5, ok(1)), C('sleep', 's1', { ms: 2 }), X(), X());
const RECANCEL_T0 = [...first(), T.fi(2, 'first'), T.consume(3), T.consume(4),
  ...jturn(4, 5, 6, 1), T.deliver('c1', ok('r'), 4), T.fi(7, 4)];
const RECANCEL_CHILD = [{ key: null, viaCmd: 2, attempt: 0, kind: 'call', ran: 1, cancelled: true, killed: false }];
const RECANCEL_OK = hist(RECANCEL_PROGRAM, [
  att({ journalOut: RECANCEL_J0, trace: RECANCEL_T0, end: { kind: 'crashed', at: 12 } }),
  att({ n: 1, journalIn: RECANCEL_J0,
    journalOut: [...RECANCEL_J0, ...J(...Array(10).fill(null), CC(2, 'sdk'), S(), N(11, ok(2)),
      O('cancelled')).slice(10)],
    trace: [...RECANCEL_T0, T.sdkIssue(10, 2, 8), T.consume(8),
      T.turn('journal', 8), T.si(11, 8), T.consume(9),
      T.consume(12), T.sample(11, 2), T.interrupt('f0', 'cancel', 8),
      T.release('s1', 'interrupt', 8), T.exit('cancelled'), LOCAL()] }),
], 'cancelled', RECANCEL_CHILD);
const RECANCEL_BAD = edit(RECANCEL_OK, (h) => {
  const a = h.attempts[1];
  a.journalOut = [...RECANCEL_J0, ...J(...Array(10).fill(null), S(),
    N(10, ok(2)), CC(2, 'sdk'), O('cancelled')).slice(10)];
  a.trace = [...RECANCEL_T0, T.consume(8), T.turn('journal', 8), T.si(10, 8),
    T.sdkIssue(12, 2, 9), T.consume(9), T.consume(11), T.sample(10, 2),
    T.interrupt('f0', 'cancel', 8), T.release('s1', 'interrupt', 8),
    T.exit('cancelled')];
  a.end.at = a.trace.length - 1;
});

// The M8 witness of issue #51 (handlerScheduler), cut down. r1 fails
// retryably while the turn opened by s1's completion awaits its sample.
// The mutant goes on past that await and delivers s1 before it settles r1.
const GAP_PROGRAM = prog([{ s: 'run', op: 'r1', behaviour: 'retryable' },
  { s: 'sleep', op: 's1', ms: 1 }, { s: 'sleep', op: 's2', ms: 1 },
  { s: 'await', op: 's1' }, { s: 'await', op: 'r1' }, ret]);
const GAP_J = J(S(), N(0, ok(0)), C('run', 'r1'), C('sleep', 's1', { ms: 1 }),
  C('sleep', 's2', { ms: 1 }), N(3, ok()), S(), N(4, ok()), N(6, ok(1)));
// Up to r1's retryable done, inside the turn awaiting the sample at 6.
const GAP_HEAD = [...first(), T.fi(2, 'first'), T.fi(3, 'first'),
  T.fi(4, 'first'), T.wrapper('r1', 2), T.enter('r1', 2), T.consume(5),
  T.turn('journal', 5), T.si(6, 5), T.wrapper('sample:6', 6),
  T.enter('sample:6', 6),
  T.done('r1', 2, 'retryable')];
const GAP_SAMPLE_DONE = [T.done('sample:6', 6, 'ok'),
  T.settle('sample:6', 6, 'ok'), T.propose('sample:6', 6, 'ok')];
const GAP_RETRY = [T.settle('r1', 2, 'retryable'), T.freeze(),
  T.propose('r1', 2, 'retryable')];
const gapAttempt = (journalOut, trace) => att({ journalOut, trace,
  effects: [eff('r1', 'retryable')],
  end: { kind: 'retry', at: trace.length - 1 } });

// The mutant's attempt 0: the sample's entries consumed, s1 delivered, and
// only then r1 settled and the attempt frozen.
const DONE_GAP_DELIVERS = hist(GAP_PROGRAM, [gapAttempt(GAP_J, [...GAP_HEAD,
  T.consume(7), ...GAP_SAMPLE_DONE, T.consume(8), T.sample(6, 1),
  T.deliver('s1', ok(), 5), ...GAP_RETRY])]);
// The base executor's attempt 0: r1 settles and the attempt freezes right
// after the done; s2's completion is consumed and the sample's closure
// finishes during the freeze, and nothing is delivered.
const DONE_GAP_SETTLES = hist(GAP_PROGRAM, [gapAttempt(GAP_J,
  [...GAP_HEAD, T.settle('r1', 2, 'retryable'), T.freeze(), T.consume(7),
    ...GAP_SAMPLE_DONE, T.propose('r1', 2, 'retryable')])]);
// The mutant's attempt with only its delivery taken out: consuming and
// applying the sample between the done and the settle is allowed.
const notDeliver = (e) => e.t !== 'deliver';
const dropDelivery = (h) => {
  const a = h.attempts[0];
  a.trace = a.trace.filter(notDeliver);
  a.end.at = a.trace.length - 1;
};
const DONE_GAP_AWAITS = edit(DONE_GAP_DELIVERS, dropDelivery);

// Histories the model produced for issue #55 (fixtures/issue55/README.md):
// the SDK cancels a call on the first cancel signal after a replay (S13),
// and the executor cancels a call its fiber exited without awaiting (S15).
const fixture = (name) => JSON.parse(readFileSync(
  new URL(`./fixtures/issue55/${name}.json`, import.meta.url), 'utf8')).history;
const ISSUE55 = Object.fromEntries(['A-S13', 'B-S13', 'C-S13', 'B-S15',
  'C-S15'].map((name) => [`ISSUE55_${name}`, fixture(name)]));

const VALID = { ...ISSUE55, FROZEN_SDK, FROZEN_SDK_PREFIX,
  DONE_SAME_TURN, RECANCEL_OK, LIFE_REPLAY, RETRY_LATE_OK, SAMPLE_KILLED_OK,
  DONE_OK, TWO_RETRY, GATE_OK, SAMPLE_OK, RETRY2, CLOSE_REABORT, EXIT_RUN,
  EXIT_CALL, EXIT_REABORT, DROP, HELD, CUT_BEFORE_SAMPLE, CUT_AFTER_SAMPLE,
  REABORT_NO_EFFECT, RETRY_ROOT, UNINT, RUN, TWO_RUNS, CRASH, LIVE, ENDED, FREEZE, CALL409, CLOSING,
  CANCEL, TWO_CANCEL, ORDER, DEADLINE, REABORT, RETAINED, UNSTARTED, SLEEPS,
  CHAIN, RACE_SLEEP, SUSP, KILLED, BLOCKED, DONE_GAP_SETTLES };

// ------------------------------------------------- counterexamples

const tr = (h, a = 0) => h.attempts[a].trace;
const setTrace = (h, trace, a = 0) => edit(h, (c) => {
  c.attempts[a].trace = trace;
  c.attempts[a].end.at = trace.length - 1;
});
// `h` with attempt 0's trace event `pos` replaced by a clock read of `L`.
const clockAt = (h, pos, L) => edit(h, (c) => {
  c.attempts[0].trace[pos] = T.clock(L);
});

// One accepted and one rejected history per predicate, in named parts that
// each meet the house limits (review mxuzcp70-rd6nzt F6). Replay, the race
// and turns:
const CASES_REPLAY = {
  // The replay draws 8 where the live attempt drew 7 under the same inputs.
  S1: [CRASH, edit(CRASH, (h) => { h.attempts[1].trace[4] = T.draw(8); })],
  // The replay issues the turn's sample before the journal's run command.
  S2: [CRASH, edit(CRASH, (h) => {
    const t = h.attempts[1].trace;
    [t[5], t[8]] = [t[8], t[5]];
  })],
  // The live attempt records a violation at position 4; the replay does not.
  S3: [CRASH, edit(CRASH, (h) => {
    h.attempts[0].trace[4] = T.violation('other');
  })],
  // Both buffered results delivered in one turn.
  S4: [TWO_RUNS, edit(TWO_RUNS, (h) => {
    const a = h.attempts[0];
    a.journalOut = [...a.journalOut.slice(0, 8), { ...O('success'), idx: 8 }];
    a.trace = [...a.trace.slice(0, 13), T.deliver('r2', ok('b'), 4),
      T.exit('success')];
    a.end.at = a.trace.length - 1;
  })],
  // A blocked-handler violation while the run's result is still awaited.
  S6: [BLOCKED, setTrace(RUN, [...first(), T.fi(2, 'first'),
    T.violation('blocked')])],
  // The first journal turn delivers r2 though r1 heads the queue.
  S7: [TWO_RUNS, edit(TWO_RUNS, (h) => {
    const t = h.attempts[0].trace;
    t[12] = T.deliver('r2', ok('b'), 4);
    t[17] = T.deliver('r1', ok('a'), 5);
  })],
};

// The clock, and the draws.
const CASES_CLOCK = {
  // A second clock read goes backwards.
  'S8.P2': [SLEEPS, edit(SLEEPS, (h) => {
    const t = h.attempts[0].trace;
    t.splice(19, 0, T.clock(1));
    h.attempts[0].end.at += 1;
  })],
  // The chain's links sum to 4 for a 3 ms sleep.
  'S8.P3P9': [CHAIN, edit(CHAIN, (h) => {
    h.attempts[0].journalOut[6].cmd.ms = 2;
  })],
  // L reads 0 after a sample of 1 was applied.
  'S8.P4': [RUN, edit(RUN, (h) => { h.attempts[0].trace[11] = T.clock(0); })],
  // L reads 3: above true time 2 + E 0 + lead 0.
  'S8.P5': [SLEEPS, clockAt(SLEEPS, 18, 3)],
  // Two overlapping 2 ms sleeps credited as 4 ms.
  'S8.P6': [SLEEPS, clockAt(SLEEPS, 18, 4)],
  // The result is delivered before its turn's sample is applied.
  'S8.P7': [RUN, edit(RUN, (h) => {
    const t = h.attempts[0].trace;
    [t[9], t[10]] = [t[10], t[9]];
  })],
  // The released sleep is credited: L reads 2 with every sample at 0.
  'S8.P8': [RACE_SLEEP, clockAt(RACE_SLEEP, 14, 2)],
  S10: [CRASH, edit(CRASH, (h) => { h.attempts[1].trace[4] = T.draw(8); })],
};

// Closing, journal order and the first cancel.
const CASES_ORDER = {
  // Closing issues a durable sleep instead of refusing it.
  S11: [CLOSING, edit(CLOSING, (h) => {
    const a = h.attempts[0];
    a.journalOut.splice(5, 0, { ...C('sleep', 's9', { ms: 1 }), idx: 5 });
    a.journalOut[6].idx = 6;
    a.trace.push(T.fi(5, 'local', 'f1'));
    a.end.at += 1;
  })],
  // The cancellation is delivered before the earlier-journaled result r1.
  S12: [ORDER, edit(ORDER, (h) => {
    const a = h.attempts[0];
    a.journalOut = J(S(), N(0, ok(0)), C('run', 'r1'), N(2, ok('v')), X(), S(),
      N(5, ok(1)), S(), N(7, ok(1)), O('cancelled'));
    a.trace = [...first(), T.fi(2, 'first'), T.consume(3),
      T.turn('journal', 4), T.si(5, 4), T.consume(4), T.consume(6),
      T.sample(5, 1), T.interrupt('f0', 'cancel', 4), ...jturn(3, 7, 8, 1),
      T.deliver('r1', ok('v'), 3), T.exit('cancelled')];
    a.end.at = a.trace.length - 1;
  })],
  // The second cancel signal interrupts the root again.
  S13: [TWO_CANCEL, edit(TWO_CANCEL, (h) => {
    h.attempts[0].trace.splice(20, 0, T.interrupt('f0', 'cancel', 9));
    h.attempts[0].end.at += 1;
  })],
};

// Finalizers and compensation keys.
const CASES_FINALIZERS = {
  // The finalizer's start is refused as if closing had begun.
  S14a: [CANCEL, edit(CANCEL, (h) => {
    const a = h.attempts[0];
    a.journalOut = J(...CANCEL_HEAD_J.slice(0, 6), O('defect'));
    a.trace = [...CANCEL_HEAD_T.slice(0, 11),
      T.violation('refusedAtClosing'), T.exit('defect')];
    a.end.at = a.trace.length - 1;
    h.outcome = { kind: 'defect' };
    h.children = [];
  })],
  // The compensation key counts the send itself: n = 4, not 3.
  S14b: [CANCEL, edit(CANCEL, (h) => {
    const j = h.attempts[0].journalOut;
    j[6].cmd.key = 'inv-1:4';
    j[8].cmd.target = 'inv-1:4';
    h.children[0].key = 'inv-1:4';
  })],
};

// The executor's cancels.
const CASES_EXECUTOR = {
  // The second cancel signal makes the executor cancel the compensation
  // child.
  S14d: [TWO_CANCEL, edit(TWO_CANCEL, (h) => {
    const a = h.attempts[0];
    const out = a.journalOut.pop();
    a.journalOut.push({ ...CC(6, 'executor'), idx: 15 }, { ...out, idx: 16 });
    a.trace.splice(17, 0, T.ri(15, 9));
    a.end.at += 1;
  })],
  // Closing writes output without cancelling the interrupted fiber's call.
  S15: [CLOSING, edit(CLOSING, (h) => {
    const a = h.attempts[0];
    a.journalOut = J(S(), N(0, ok(0)), C('call', 'c1'),
      N(2, { invocationId: 'k1' }), O('success'));
    a.trace.pop();
    a.end.at -= 1;
    h.children[0].cancelled = false;
  })],
};

// The runs' records by how an attempt ends.
const CASES_RUNS = {
  // Output is written before the retained run's result is journaled.
  S16a: [RETAINED, edit(RETAINED, (h) => {
    const a = h.attempts[0];
    a.journalOut = [...a.journalOut.slice(0, 7), { ...O('success'), idx: 7 }];
    a.trace = a.trace.slice(0, 16);
    a.end.at = 15;
  })],
  // While frozen, the executor consumes a result and runs a turn for it.
  S16b: [FREEZE, edit(FREEZE, (h) => {
    const a = h.attempts[0];
    a.journalOut = CRASH_J1.slice(0, 4);
    a.trace.push(T.consume(3), T.turn('journal', 3));
    a.end.at = 7;
  })],
  // A closure executing when the attempt suspends.
  S16c: [SUSP, hist(RUN.program, [att({
    journalOut: J(S(), N(0, ok(0)), C('run', 'r1')),
    trace: [...first(), T.fi(2, 'first')], effects: [eff('r1', null)],
    end: { kind: 'suspended', at: 4 } })])],
};

// Cuts, kills, retained runs and aborts.
const CASES_CUTS = {
  // The run lost at the Ended cut is not executed again.
  S16d: [ENDED, edit(ENDED, (h) => { h.attempts[1].effects = []; })],
  // The run lost at the crash is not executed again.
  S16e: [CRASH, edit(CRASH, (h) => { h.attempts[1].effects = []; })],
  // An attempt follows a kill.
  S16f: [KILLED, edit(KILLED, (h) => {
    h.attempts.push({ ...structuredClone(CRASH.attempts[1]),
      journalIn: h.attempts[0].journalOut });
  })],
  // The retained run's result reaches the fiber that lost the race.
  S17: [RETAINED, edit(RETAINED, (h) => {
    h.attempts[0].trace.push(T.deliver('r1', ok('late'), 'local'));
    h.attempts[0].end.at += 1;
  })],
  // A run that maps the abort to an error of its own is journaled as an
  // abort.
  S18: [DEADLINE, edit(DEADLINE, (h) => {
    h.program.fibers[0].body[0].behaviour = 'mapAbort';
    h.attempts[0].effects = [eff('r1', 'retryable')];
  })],
};

// Deadlines, the gate, outcomes, cuts, closing and warnings.
const CASES_ENDS = {
  // The deadline abort precedes the consumption of the deadline's
  // completion.
  S19: [DEADLINE, edit(DEADLINE, (h) => {
    const t = h.attempts[0].trace;
    [t[6], t[7]] = [t[7], t[6]];
  })],
  // On replay the closure is entered though the journal holds its deadline.
  S20: [REABORT, edit(REABORT, (h) => {
    h.attempts[1].effects = [eff('r1', 'aborted', { attempt: 1 })];
  })],
  // A child's 409 is reported as the parent's cancellation.
  S21: [CALL409, edit(CALL409, (h) => {
    h.attempts[0].journalOut[7].outcome.kind = 'cancelled';
    h.outcome = { kind: 'cancelled' };
  })],
  // An Ended cut leaves an executing run unaborted.
  S22: [ENDED, edit(ENDED, (h) => {
    const a = h.attempts[0];
    a.trace = a.trace.filter((e) => e.t !== 'abort');
    a.effects = [eff('r1', null)];
  })],
};

// Closing and the warnings.
const CASES_CLOSING = {
  // Closing writes output without interrupting the live forked fiber.
  S23: [CLOSING, edit(CLOSING, (h) => {
    const a = h.attempts[0];
    a.trace.splice(7, 2);
    a.end.at -= 2;
  })],
  // The first warning names a run whose result was already consumed.
  S25: [RETAINED, edit(RETAINED, (h) => {
    const t = h.attempts[0].trace;
    t.splice(16, 2);
    t.push(T.warn(1, ['r1'], 3));
  })],
  // The second warning is emitted twice for the same run.
  S26: [RETAINED, edit(RETAINED, (h) => {
    h.attempts[0].trace.splice(17, 0, T.warn(2, ['r1'], 10));
    h.attempts[0].end.at += 1;
  })],
};

const CASES = { ...CASES_REPLAY, ...CASES_CLOCK, ...CASES_ORDER,
  ...CASES_FINALIZERS, ...CASES_EXECUTOR, ...CASES_RUNS, ...CASES_CUTS,
  ...CASES_ENDS, ...CASES_CLOSING };

// Extra counterexamples beyond one per predicate.
// extra10:S7, the counterexample for a journal turn whose cause is wrong.
// It used to name no cause at all, a turn without its required entryIdx,
// which no longer decodes (review mxuuxod1-uk8nkt F9). It now names entry
// 1, the first turn's sample result: consumed before it, but no cause.
const NO_CAUSE_TURN = edit(RUN, (h) => {
  h.attempts[0].trace[6] = T.turn('journal', 1);
});

// Two named parts, each within the house limits (review mxuzcp70-rd6nzt
// F6); EXTRA joins them in their old order.
const EXTRA_FIRST = [
  // A journal turn applies two samples.
  ['S8.P8', edit(RUN, (h) => {
    const t = h.attempts[0].trace;
    t.splice(10, 0, T.sample(0, 1));
    h.attempts[0].end.at += 1;
  })],
  // A call issued after the cancel signal was consumed stays a plain call.
  ['S13', edit(CANCEL, (h) => {
    h.attempts[0].journalOut[6].cmd = { c: 'call', op: 'c1' };
  })],
  // The closure is entered with its signal already aborted.
  ['S20', edit(DEADLINE, (h) => {
    h.attempts[0].effects = [eff('r1', 'aborted', { abortedAtEntry: true })];
  })],
  // A retried attempt decides a final outcome.
  ['S21', edit(FREEZE, (h) => { h.attempts.pop(); })],
  // A crashed attempt keeps producing events.
  ['S22', edit(CRASH, (h) => { h.attempts[0].end.at = 3; })],
];

const EXTRA_SECOND = [
  // The executor cancels a call that had already completed.
  ['S15', edit(CALL409, (h) => {
    const a = h.attempts[0];
    a.journalOut.splice(7, 0, { ...CC(2, 'executor'), idx: 7 });
    a.journalOut[8].idx = 8;
    a.trace.push(T.ii(7, 3));
    // de-20: the cancel lies inside the attempt, which S15 now requires.
    a.end.at += 1;
  })],
  // An entry consumed past a run result the race skipped.
  ['S4', edit(TWO_RUNS, (h) => {
    const t = h.attempts[0].trace;
    t.splice(9, 1);
    t.splice(14, 0, T.consume(5));
  })],
  // A retryable closure failure ends in output.
  ['S16b', edit(RUN, (h) => {
    h.attempts[0].effects = [eff('r1', 'retryable')];
  })],
];

const EXTRA = [...EXTRA_FIRST, ...EXTRA_SECOND];

// Counterexamples for the revised format.
EXTRA.push(
  // The dropped loser's result gets a turn and a sample.
  ['S12', edit(DROP, (h) => {
    const a = h.attempts[0];
    a.journalOut = J(...a.journalOut.slice(0, 8), S(), N(8, ok(0)),
      O('success'));
    a.trace.splice(15, 0, ...jturn(6, 8, 9, 0));
    a.end.at = a.trace.length - 1;
  })],
  // Turns take the two buffered results out of queue order.
  ['S7', edit(TWO_RUNS, (h) => {
    const t = h.attempts[0].trace;
    t[7] = T.turn('journal', 5);
    t[12] = T.deliver('r2', ok('b'), 5);
    t[13] = T.turn('journal', 4);
    t[17] = T.deliver('r1', ok('a'), 4);
  })],
  // A journal turn that names no cause.
  ['S7', NO_CAUSE_TURN],
  // A closure refused while its signal is live: not a held closure.
  ['S20', edit(HELD, (h) => {
    h.attempts[0].effects = [eff('r1', null, { entered: false })];
  })],
  // The first cancel's turn ran past its sample (the root read the clock)
  // and its work visibly closed (the race consumed a second signal) without
  // interrupting the root, then the attempt was killed. A kill inside K1's
  // work would excuse the interrupt (Terms, "Obligations inside a turn").
  ['S13', edit(CUT_AFTER_SAMPLE, (h) => {
    const a = h.attempts[0];
    a.journalOut.push({ ...X(), idx: 6 });
    a.trace.push(T.clock(1), T.consume(6));
    a.end.at += 2;
  })],
  // The retried run neither executes again nor is refused with its abort.
  ['S16b', edit(FREEZE, (h) => { h.attempts[1].effects = []; })],
  // A retryable root exit writes Output.
  ['S21', edit(RETRY_ROOT, (h) => {
    h.attempts[0].journalOut.push({ ...O('success'), idx: 2 });
  })],
  // The replay issued a command different from the journal's.
  ['S2', edit(CRASH, (h) => { h.attempts[1].end.detail = 'mismatch'; })],
  // The race consumes the released loser's result.
  ['S4', edit(RACE_SLEEP, (h) => {
    const a = h.attempts[0];
    a.journalOut = J(...a.journalOut.slice(0, 7), N(3, ok()), O('success'));
    a.trace.splice(14, 0, T.consume(7));
    a.end.at += 1;
  })],
);

// Counterexamples for exit releases.
const EXIT_OUTPUT_EARLY = edit(EXIT_RUN, (h) => {
  const a = h.attempts[0];
  a.journalOut = J(S(), N(0, ok(0)), C('run', 'r1'), O('success'));
  a.trace = a.trace.filter((e) => e.t !== 'consume' || e.entryIdx !== 3);
  a.end.at -= 1;
  a.effects = [];
});
// Leaves out the issue of journal command `cmdIdx`.
const withoutIssue = (cmdIdx) => (e) =>
  !(e.t === 'issue' && e.cmdIdx === cmdIdx);
EXTRA.push(
  // The executor does not cancel the unawaited call at exit.
  ['S15', edit(EXIT_CALL, (h) => {
    const a = h.attempts[0];
    a.journalOut = J(S(), N(0, ok(0)), C('call', 'c1'), N(2, { invocationId: 'k1' }),
      O('success'));
    a.trace = a.trace.filter(withoutIssue(4));
    a.end.at -= 1;
    h.children[0].cancelled = false;
  })],
  // The unawaited run is not aborted at exit.
  ['S18', edit(EXIT_RUN, (h) => {
    const a = h.attempts[0];
    a.trace = a.trace.filter((e) => e.t !== 'abort');
    a.end.at -= 1;
  })],
  // Output written before the retained run's result was consumed.
  ['S17', EXIT_OUTPUT_EARLY],
  ['S23', EXIT_OUTPUT_EARLY],
  // On replay the closure is entered although the journal rebuilds the
  // exit abort.
  ['S20', edit(EXIT_REABORT, (h) => {
    h.attempts[1].effects = [eff('r1', 'ok', { attempt: 1 })];
  })],
);

EXTRA.push(['S20', edit(CLOSE_REABORT, (h) => {
  // The replay enters the closure that closing's interruption aborted.
  h.attempts[1].effects = [eff('r1', 'ok', { attempt: 1 })];
})]);

EXTRA.push(
  ['S20', GATE_BAD],             // C24 entry gate
  ['S20', SAMPLE_WAIT],          // M7: a sample waited at the gate
  ['S20', SAMPLE_HELD],          // M7: output with a sample's wrapper held
  ['S16b', RETRY_NO_FREEZE],     // C18: no freeze after a retryable settle
  ['S16b', RETRY_ENTERS],        // C18: a closure entered after it
  ['S16b', RETRY_BAD_ORDER],     // M2: success proposed after the failure
  ['S16b', RETRY_DELIVERS],      // M8: a delivery after the retryable settle
  ['S16b', RETRY_EARLY_FREEZE],  // M8: freeze before the retryable settle
);

EXTRA.push(
  ['S1', edit(LIFE_REPLAY, (h) => { h.attempts[1].trace[4] = T.draw(8); })],
  ['S16b', RETRY_LATE_BAD],      // M2: a success settled in the freeze, proposed late
  ['S20', SAMPLE_KILLED_HELD],   // M7: a kill with a sample's wrapper held
  ['S16b', DONE_HELD],           // M8: settlement held past the next turn's command
  ['S16b', TWO_RETRY_BAD],       // M8: freeze on a later retryable completion
);

EXTRA.push(
  ['S16b', DONE_NEXT_TURN],   // M8: a closing turn between a done and its settle
  ['S13', RECANCEL_BAD],      // the second signal makes the SDK cancel c1 again
);

EXTRA.push(
  // M8, §7.4: a delivery between a retryable done and its settle (#51)
  ['S16b', DONE_GAP_DELIVERS],
);

// Counterexamples for a cancel at a fiber's exit (amended S15): in B-S15 the
// root releases c1 with cause "exit" just before the executor cancels it,
// and the root exits after that. Each edit takes away the occasion.
const editExitRelease = (change) => edit(ISSUE55['ISSUE55_B-S15'], (h) => {
  const release = h.attempts[1].trace
    .find((e) => e.t === 'release' && e.op === 'c1');
  change(release);
});
const releasedByRace = (release) => { release.cause = 'race'; };
const releasedByOther = (release) => { release.fiber = 'f1'; };
// The program gains a second fiber, f1, that does not own c1, so the release
// comes from a declared fiber.
const OTHER_FIBER = { id: 'f1', daemon: false, body: [ret] };
const addOtherFiber = (h) => { h.program.fibers.push(OTHER_FIBER); };
const releasedByDeclaredOther = edit(editExitRelease(releasedByOther),
  addOtherFiber);
EXTRA.push(
  // released for a lost race: the fiber was neither interrupted nor exited.
  // S15 accepted this before de-20; under HISTORY.md a release by the owner
  // owes the cancel whatever its cause, so S15 accepts it now, and H4 (a
  // race release needs the race's winner delivered first) rejects it.
  ['H', editExitRelease(releasedByRace)],
  // released at exit, but by f1, a declared fiber that did not issue c1
  ['S15', releasedByDeclaredOther],
);

// As B-S15, but the executor cancels c1 before the root releases it at exit,
// and the attempt ends (crashed) at that release, before any later consume
// and before the root exits. Nothing then owes the cancel, so only the
// permission half can reject it: the release must come before the cancel.
const cancelBeforeExitRelease = (h) => {
  const a = h.attempts[1];
  const r = a.trace.findIndex((e) => e.t === 'release' && e.op === 'c1');
  const [release, cancel] = a.trace.slice(r, r + 2);
  a.trace = [...a.trace.slice(0, r), cancel, release];
  a.journalOut = a.journalOut.filter((e) => e.e !== 'output');
  a.end = { kind: 'crashed', at: a.trace.length - 1 };
  h.outcome = null;
};
EXTRA.push(
  // the executor cancels c1 before its fiber's exit releases it
  ['S15', edit(ISSUE55['ISSUE55_B-S15'], cancelBeforeExitRelease)],
);

// RECANCEL_OK with its SDK cancel journaled live by attempt 0, on the first
// signal (8) and with its sdkIssue; attempt 1 replays that same command but
// its sdkIssue names the later signal (9).
const RECANCEL_LIVE_J = RECANCEL_OK.attempts[1].journalOut.slice(0, 11);
const issuedLive = (a) => {
  a.journalOut = RECANCEL_LIVE_J;
  a.trace.push(T.sdkIssue(10, 2, 8));
  a.end.at = a.trace.length - 1;
};
const namesLaterSignal = (e) => {
  if (e.t === 'sdkIssue') e.signalIdx = 9;
};
const replayRecancel = (h) => {
  issuedLive(h.attempts[0]);
  h.attempts[1].journalIn = RECANCEL_LIVE_J;
  h.attempts[1].trace.forEach(namesLaterSignal);
};
EXTRA.push(
  // a replayed SDK cancel attributed to the second signal
  ['S13', edit(RECANCEL_OK, replayRecancel)],
);

// Accepted by one predicate: a retried run refused at the gate on the next
// attempt, with its terminal abort journaled (S16(d), "unless S20 applies").
const FREEZE_REFUSED = edit(FREEZE, (h) => {
  const a = h.attempts[1];
  a.journalOut[3].value = { terminal: 'aborted' };
  a.effects = [eff('r1', 'aborted', { attempt: 1, entered: false, abortedAtEntry: true })];
});
const ACCEPT_ONLY = [['S16b', FREEZE_REFUSED], ['S16e', REABORT_NO_EFFECT],
  // #51: settled at once after the done; consumed and sampled, not delivered
  ['S16b', DONE_GAP_SETTLES], ['S16b', DONE_GAP_AWAITS]];

// S4's deadline branch (#59). A deadline sleep is pending until its own
// completion or its run's result is consumed, so once the run's result is
// consumed the race may not consume the deadline's completion.

// r1 finishes inside its 2-tick deadline and the race consumes its result;
// the deadline's completion, journaled after it, is then consumed as well.
const LATE_DEADLINE = hist(
  prog([{ s: 'run', op: 'r1', behaviour: 'ok', deadline: 2 },
    { s: 'await', op: 'r1' }, ret]),
  [att({
    journalOut: J(S(), N(0, ok(0)), C('run', 'r1'),
      C('sleep', 'deadline', { ms: 2 }), N(2, ok('v')), N(3, ok()), S(),
      N(6, ok(2)), O('success')),
    trace: [...first(), T.fi(2, 'first'), T.di(3, 2), T.consume(4),
      T.consume(5), ...jturn(4, 6, 7, 2), T.deliver('r1', ok('v'), 4),
      T.exit('success')],
    effects: [eff('r1', 'ok')],
  })], 'success');

// r2's retryable failure freezes the attempt while r1, with a 2-tick
// deadline, is still running. The race goes on consuming during the freeze.
const FROZEN_DEADLINE_PROGRAM = prog([
  { s: 'run', op: 'r1', behaviour: 'ok', deadline: 2 },
  { s: 'run', op: 'r2', behaviour: 'retryable' },
  { s: 'await', op: 'r1' }, { s: 'await', op: 'r2' }, ret]);
const FROZEN_DEADLINE_J = [S(), N(0, ok(0)), C('run', 'r1'),
  C('sleep', 'deadline', { ms: 2 }), C('run', 'r2')];
const FROZEN_DEADLINE_T = [...first(), T.fi(2, 'first'), T.di(3, 2),
  T.fi(4, 'first'),
  T.wrapper('r2', 4), T.enter('r2', 4), T.settle('r2', 4, 'retryable'),
  T.freeze()];
const frozenDeadline = (tail, consumes, r1) => hist(FROZEN_DEADLINE_PROGRAM, [
  att({ journalOut: J(...FROZEN_DEADLINE_J, ...tail),
    trace: [...FROZEN_DEADLINE_T, ...consumes,
      T.propose('r2', 4, 'retryable')],
    effects: [eff('r1', r1), eff('r2', 'retryable')],
    end: { kind: 'retry', at: FROZEN_DEADLINE_T.length + consumes.length } }),
]);
// While frozen, r1's result is consumed, then its deadline's completion.
const FROZEN_LATE_DEADLINE = frozenDeadline([N(2, ok('a')), N(3, ok())],
  [T.consume(5), T.consume(6)], 'ok');
// While frozen, the deadline's completion is consumed first, r1 is aborted
// for it, and then r1's aborted result is consumed.
const FROZEN_EARLY_DEADLINE = frozenDeadline(
  [N(3, ok()), N(2, { terminal: 'aborted' })],
  [T.consume(5), T.abort('r1', 'deadline'), T.consume(6)], 'aborted');

EXTRA.push(
  ['S4', LATE_DEADLINE],          // deadline consumed after its run's result
  ['S4', FROZEN_LATE_DEADLINE],   // the same, during the freeze
);
ACCEPT_ONLY.push(
  ['S4', DEADLINE],               // deadline consumed before its run's result
  ['S4', FROZEN_EARLY_DEADLINE],  // the same, during the freeze
);

// The message each new S4 rejection must give, so the case is shown to be
// rejected by the deadline branch and not by another of S4's checks.
const DEADLINE_MSG =
  "race consumed a deadline completion after its run's result";
const MESSAGES = [['LATE_DEADLINE', LATE_DEADLINE, 'S4', DEADLINE_MSG],
  ['FROZEN_LATE_DEADLINE', FROZEN_LATE_DEADLINE, 'S4', DEADLINE_MSG]];

// ------------------------------- de-20: the recorded causes, and H

// Histories for #61, #62 and #63 (de-18's fixtures, rebuilt with the new
// fields) and for the tables of the approved design's Appendix A. Closure
// lifecycle events are left out where nothing turns on them. Keys count the
// durable commands before the send (S14(b)).

const idOf = (of) => N(of, { invocationId: `k${of}` });
const sendOf = (op, key) => C('send', op, { key });
const attachOf = (op, key) => C('attach', op, { target: key });
const sleepOf = (op, ms = 1) => C('sleep', op, { ms });
const callOf = (op) => C('call', op);
const sendChild = (viaCmd, key, o = {}) => ({ key, viaCmd, attempt: 1,
  kind: 'send', ran: 1, cancelled: false, killed: false, ...o });
const callChild = (viaCmd, o = {}) => ({ key: null, viaCmd, attempt: 0,
  kind: 'call', ran: 1, cancelled: false, killed: false, ...o });
const endAt = (kind, trace) => ({ kind, at: trace.length - 1 });
const suspended = (trace) => endAt('suspended', trace);
// One attempt that ends as `kind` after its last event.
const one = (o, kind = 'output') => att({ ...o, end: endAt(kind, o.trace) });
const insertAt = (h, pos, events, a = 1) => edit(h, (c) => {
  c.attempts[a].trace.splice(pos, 0, ...events);
  c.attempts[a].end.at += events.length;
});
const LATER_MSG = 'a later cancel signal changed what handler code observes';
const LOST_MSG = 'finalizer did not receive the child outcome';

// Attempt 0 of a path that starts `ended`: cut while the first sample is
// pending. Attempt 1 replays that sample command.
const ENDED_FIRST = att({ journalOut: J(S()),
  trace: [T.turn('first'), T.si(0, 'first')], end: { kind: 'ended', at: 1 } });
const replayOf = (entries, trace, end = suspended(trace)) => att({ n: 1,
  journalIn: J(S()), journalOut: J(...entries), trace, end });
const afterEnded = (program, entries, trace, o = {}) => hist(program,
  [ENDED_FIRST, replayOf(entries, trace, o.end)], o.outcome ?? null,
  o.children ?? []);

// The first turn, with two cancel signals consumed while its sample is
// pending.
const TWO_SIGNALS_FIRST = [T.turn('first'), T.si(0, 'first'), T.consume(1),
  T.consume(2), T.consume(3), T.sample(0, 0)];

// #61, program 30363: `call c1; uninterruptible { await c1 }`, path
// `ended, cancel, cancel, sample:0:0, sample:5:0, sample:7:0, id:4,
// suspend`. c1 is a send (a cancel signal was consumed) issued before K1,
// so not a compensation. K1 (turn 1) interrupts the root inside its region,
// which releases nothing; the second cancel's turn (2) only takes its
// sample. The id of send 4 is consumed after that turn's work and owes the
// attach (f0 still holds c1), issued next (M3).
const P30363 = (result) => prog([{ s: 'call', op: 'c1', result },
  { s: 'uninterruptible', body: [{ s: 'await', op: 'c1' }] }]);
const A_E = [S(), X(), X(), N(0, ok(0)), sendOf('c1', 'inv:1'), S(),
  N(5, ok(0)), S(), N(7, ok(0)), idOf(4), attachOf('c1', 'inv:1')];
const A_HEAD = [...TWO_SIGNALS_FIRST, T.fi(4, 'first'), ...jturn(1, 5, 6, 0),
  T.interrupt('f0', 'cancel', 1), ...jturn(2, 7, 8, 0)];
const A_TAIL = [T.consume(9), T.ii(10, 9, 'f0')];
const A_CHILD = { children: [sendChild(4, 'inv:1')] };
const variantA = (entries, tail, result = 'ok') =>
  afterEnded(P30363(result), entries, [...A_HEAD, ...tail], A_CHILD);
const S13_30363 = variantA(A_E, A_TAIL);
const S13_30363_TERMINAL = variantA(A_E, A_TAIL, 'terminal');

// #61: `[sleep s1, ensuring {await s1} {call c1, await c1}]`, path `ended,
// cancel, cancel, sample:0:0, sample:5:0, sample:8:0, id:7, suspend`. The
// finalizer's send, issued in K1's work, is a compensation.
const FIN_SEND_PROGRAM = prog([{ s: 'sleep', op: 's1', ms: 1 },
  { s: 'ensuring', body: [{ s: 'await', op: 's1' }],
    finalizer: [{ s: 'call', op: 'c1', result: 'ok' },
      { s: 'await', op: 'c1' }] }]);
const FIN_E = [S(), X(), X(), N(0, ok(0)), sleepOf('s1'), S(), N(5, ok(0)),
  sendOf('c1', 'inv:3'), S(), N(8, ok(0)), idOf(7), attachOf('c1', 'inv:3')];
const FIN_T = [...TWO_SIGNALS_FIRST, T.fi(4, 'first'), ...jturn(1, 5, 6, 0),
  T.interrupt('f0', 'cancel', 1), T.release('s1', 'interrupt', 1), T.fi(7, 1),
  ...jturn(2, 8, 9, 0), T.consume(10), T.ii(11, 10, 'f0')];
const FIN_CHILD = { children: [sendChild(7, 'inv:3')] };
const S13_FINALIZER_SEND = afterEnded(FIN_SEND_PROGRAM, FIN_E, FIN_T,
  FIN_CHILD);

// #61: `[call c1, ensuring {await c1} {sleep s1, await s1}]`, path `ended,
// cancel, cancel, sample:0:0, sample:5:0, sample:8:0, id:4, suspend`. K1
// releases c1 (its await is in the ensuring body, outside the finalizer)
// before its id arrives; when the id is consumed, the executor issues the
// cancel it owes (S15, section 3).
const PC = (calls) => prog([...calls.map((op) =>
  ({ s: 'call', op, result: 'ok' })),
{ s: 'ensuring', body: [{ s: 'await', op: 'c1' }],
  finalizer: [{ s: 'sleep', op: 's1', ms: 1 }, { s: 'await', op: 's1' }] }]);
const C_E = [S(), X(), X(), N(0, ok(0)), sendOf('c1', 'inv:1'), S(),
  N(5, ok(0)), sleepOf('s1'), S(), N(8, ok(0))];
const C_HEAD = [...TWO_SIGNALS_FIRST, T.fi(4, 'first'), ...jturn(1, 5, 6, 0),
  T.interrupt('f0', 'cancel', 1), T.release('c1', 'interrupt', 1), T.fi(7, 1),
  ...jturn(2, 8, 9, 0)];
const C_CHILD = { children: [sendChild(4, 'inv:1', { cancelled: true })] };
const variantC = (entries, tail) =>
  afterEnded(PC(['c1']), [...C_E, ...entries], [...C_HEAD, ...tail], C_CHILD);
const S13_EXECUTOR_CANCEL = variantC([idOf(4), CC(4, 'executor')],
  [T.consume(10), T.ii(11, 10)]);

// The id of send 4 consumed while the second cancel's turn waits for its
// sample, and the attach issued then, outside every turn's work.
const S13_ID_IN_PENDING = afterEnded(P30363('ok'),
  [...A_E.slice(0, 8), idOf(4), attachOf('c1', 'inv:1'), N(7, ok(0))],
  [...A_HEAD.slice(0, 14), T.consume(8), T.ii(9, 8, 'f0'), T.consume(10),
    T.sample(7, 0)], A_CHILD);

// Must fail S13: the second cancel's turn itself delivers, interrupts or has
// handler code issue a command (parts 2 and 3); then the same events named
// for that turn but outside its work, after the id and its attach (part 2
// alone; H1 rejects the label).
const A_NO_ID = A_E.slice(0, 9);
const LATER_DELIVERS = variantA(A_NO_ID, [T.deliver('c1', ok('x'), 2)]);
const LATER_INTERRUPTS = variantA(A_NO_ID,
  [T.interrupt('f0', 'timeout', 2)]);
const LATER_ISSUES = variantA([...A_NO_ID, sleepOf('s9')], [T.fi(9, 2)]);
const ID_THEN_DELIVERS = variantA(A_E,
  [...A_TAIL, T.deliver('c1', ok('x'), 2)]);
const ID_THEN_INTERRUPTS = variantA(A_E,
  [...A_TAIL, T.interrupt('f0', 'timeout', 2)]);
const A_ID = A_E.slice(0, 10);
const ID_THEN_HANDLER = variantA([...A_ID, sleepOf('s9')],
  [T.consume(9), T.fi(10, 2)]);
// finding 6: handler code in K2's work, split into two negatives.
const CLOCK_IN_K2 = insertAt(S13_30363, 16, [T.clock(0)]);
const EXIT_IN_K2 = insertAt(S13_30363, 16, [T.exit('cancelled')]);
// second look: a clock read after K2's turn event and before its sample,
// outside every turn's work (H1).
const CLOCK_BEFORE_SAMPLE = insertAt(S13_30363, 13, [T.clock(0)]);

// Must fail H3: the id owes the attach of c1 under inv:1, for f0; each
// fixture changes one of the op, the key and the fiber.
const ID_THEN_OTHER_ATTACH = variantA([...A_ID, attachOf('c2', 'inv:1')],
  A_TAIL);
const ID_THEN_WRONG_KEY = variantA([...A_ID, attachOf('c1', 'inv:9')],
  A_TAIL);
const lastIssueBy = (fiber) => (h) => {
  h.attempts[1].trace.at(-1).fiber = fiber;
};
// The program declares f1 (never forked), so only the actor is wrong (H0
// rejects an undeclared fiber, R30).
const ATTACH_BY_OTHER = edit(S13_30363, (h) => {
  h.program.fibers.push({ id: 'f1', daemon: false, body: [] });
  lastIssueBy('f1')(h);
});
// D10: the id of the held send consumed, the attach it owes never issued,
// and no stop: the attempt suspends.
const D10_NO_ATTACH = variantA(A_ID, [T.consume(9)]);
// A second id notification of send 4, after the first was consumed and its
// attach issued, owes nothing.
const SECOND_ID = variantA([...A_E, N(4, { invocationId: 'k4b' }),
  attachOf('c1', 'inv:1')], [...A_TAIL, T.consume(11), T.ii(12, 11, 'f0')]);
// second look: #61's first program with c1 released at K1, inside the
// region that awaits it, then the cancel its id owes (H4).
const REGION_RELEASE_30363 = afterEnded(P30363('ok'),
  [...A_E.slice(0, 10), CC(4, 'executor')],
  [...A_HEAD.slice(0, 12), T.release('c1', 'interrupt', 1),
    ...A_HEAD.slice(12), T.consume(9), T.ii(10, 9)],
  { children: [sendChild(4, 'inv:1', { cancelled: true })] });

// Must fail H3: the id of c1 owes the cancel of c1 (target 4); the executor
// cancels c2, which f0 still holds.
const ID_THEN_OTHER_CANCEL = afterEnded(PC(['c1', 'c2']),
  [S(), X(), X(), N(0, ok(0)), sendOf('c1', 'inv:1'), sendOf('c2', 'inv:2'),
    S(), N(6, ok(0)), sleepOf('s1'), S(), N(9, ok(0)), idOf(4),
    CC(5, 'executor')],
  [...TWO_SIGNALS_FIRST, T.fi(4, 'first'), T.fi(5, 'first'),
    ...jturn(1, 6, 7, 0), T.interrupt('f0', 'cancel', 1),
    T.release('c1', 'interrupt', 1), T.fi(8, 1), ...jturn(2, 9, 10, 0),
    T.consume(11), T.ii(12, 11)],
  { children: [sendChild(4, 'inv:1'),
    sendChild(5, 'inv:2', { cancelled: true })] });

// Must fail H3: a result notification of a send (finding 9, STALE_CANCEL as
// written), consumed and left unconsumed. A send has no result but its id,
// so the cancel the id owes stays owed and is issued.
const STALE_CANCEL = variantC([N(4, ok('v')), idOf(4), CC(4, 'executor')],
  [T.consume(10), T.consume(11), T.ii(12, 11)]);
const STALE_CANCEL_UNCONSUMED = variantC(
  [N(4, ok('v')), idOf(4), CC(4, 'executor')], [T.consume(11), T.ii(12, 11)]);
// Must fail H3: a plain call issued before any cancel signal, released at
// K1, whose result is consumed before its id: completed, so the id owes no
// cancel.
const STALE_CANCEL_CALL = hist(PC(['c1']), [one({
  journalOut: J(S(), N(0, ok(0)), callOf('c1'), X(), S(), N(4, ok(1)),
    sleepOf('s1'), N(2, ok('v')), idOf(2), CC(2, 'executor')),
  trace: [...first(), T.fi(2, 'first'), T.consume(3), ...jturn(3, 4, 5, 1),
    T.interrupt('f0', 'cancel', 3), T.release('c1', 'interrupt', 3),
    T.fi(6, 3), T.consume(7), T.consume(8), T.ii(9, 8)],
}, 'suspended')], null, [callChild(2, { cancelled: true })]);
// Must fail H3: the id-shaped notification of a declared sleep owes nothing,
// though the sleep was released before it was consumed.
const SLEEP_CANCEL = afterEnded(prog([{ s: 'sleep', op: 's0', ms: 1 },
  { s: 'ensuring', body: [{ s: 'await', op: 's0' }],
    finalizer: [{ s: 'sleep', op: 's1', ms: 1 }, { s: 'await', op: 's1' }] }]),
[S(), X(), X(), N(0, ok(0)), sleepOf('s0'), S(), N(5, ok(0)), sleepOf('s1'),
  S(), N(8, ok(0)), idOf(4), CC(4, 'executor')],
[...TWO_SIGNALS_FIRST, T.fi(4, 'first'), ...jturn(1, 5, 6, 0),
  T.interrupt('f0', 'cancel', 1), T.release('s0', 'interrupt', 1),
  T.fi(7, 1), ...jturn(2, 8, 9, 0), T.consume(10), T.ii(11, 10)]);
// Must fail H3: the owed cancel's cause names a cancel entry, not the id.
const ID_NAMES_CANCEL = edit(S13_EXECUTOR_CANCEL, (h) => {
  h.attempts[1].trace.at(-1).cause = byId(1);
});
// Must fail H3: the owed cancel issued for a fiber; the executor's cancel
// acts for none.
const CANCEL_BY_FIBER = edit(S13_EXECUTOR_CANCEL, lastIssueBy('f0'));
// Must fail H2: a cancel passed off as handler code (cause fiber), in a
// turn's work it names, with nothing owing it either (H3).
const CANCEL_CAUSE_FIBER = variantC([CC(4, 'executor')],
  [issue(10, null, byF(2))]);
// Must fail H4: c1 released by f1, a declared fiber that does not hold it.
// The release is by exit, which f1's later events do not contradict, and
// the cancel the id then owes is issued, so H4's holder rule alone rejects.
const RELEASE_BY_OTHER = edit(S13_EXECUTOR_CANCEL, (h) => {
  h.program.fibers.push({ id: 'f1', daemon: false, body: [ret] });
  const r = h.attempts[1].trace.find((e) => e.t === 'release');
  Object.assign(r, { fiber: 'f1', cause: 'exit' });
});

// --------------------------------------------- #62, K4 and the cut (S14(d))

// K4: `[sleep s1 1ms, ensuring {await s1} {call c1 ok, sleep s2 1ms,
// race [c1, s2]}]` after `ended, cancel, sample:0:0, sample:4:0`. The
// finalizer issues the compensation send 6 and sleep 7, then races them.
const K4_FINALIZER = [{ s: 'call', op: 'c1', result: 'ok' },
  { s: 'sleep', op: 's2', ms: 1 }, { s: 'race', ops: ['c1', 's2'] }];
const K4 = prog([{ s: 'sleep', op: 's1', ms: 1 },
  { s: 'ensuring', body: [{ s: 'await', op: 's1' }],
    finalizer: K4_FINALIZER }]);
const K4_E = [S(), X(), N(0, ok(0)), sleepOf('s1'), S(), N(4, ok(0)),
  sendOf('c1', 'inv:3'), sleepOf('s2')];
const K4_HEAD = [T.turn('first'), T.si(0, 'first'), T.consume(1),
  T.consume(2), T.sample(0, 0), T.fi(3, 'first'), ...jturn(1, 4, 5, 0),
  T.interrupt('f0', 'cancel', 1), T.release('s1', 'interrupt', 1),
  T.fi(6, 1), T.fi(7, 1)];
const k4 = (entries, tail, program = K4) => afterEnded(program,
  [...K4_E, ...entries, O('cancelled')], [...K4_HEAD, ...tail],
  { end: { kind: 'output', at: K4_HEAD.length + tail.length - 1 },
    outcome: 'cancelled', children: [sendChild(6, 'inv:3')] });
// The race decided for s2 in turn `turn`: c1 released, the root exits.
const s2Wins = (turn) => [T.deliver('s2', ok(), turn),
  T.interrupt('f0', 'race', turn), T.release('c1', 'race', turn),
  T.exit('cancelled'), LOCAL()];
const ATTACH_K4 = attachOf('c1', 'inv:3');

// `fire:7, id:6, done:11, sample:9:0`: timeout, id, attach, outcome.
const K4_TIMEOUT_FIRST = k4([N(7, ok()), S(), idOf(6), ATTACH_K4,
  N(11, ok('done')), N(9, ok(0))],
[T.consume(8), T.turn('journal', 8), T.si(9, 8), T.consume(10),
  T.ii(11, 10, 'f0'), T.consume(12), T.consume(13), T.sample(9, 0),
  ...s2Wins(8)]);
// `id:6, fire:7, done:9, sample:11:0`: id, attach, timeout, outcome.
const K4_ID_FIRST = k4([idOf(6), ATTACH_K4, N(7, ok()), S(),
  N(9, ok('done')), N(11, ok(0))],
[T.consume(8), T.ii(9, 8, 'f0'), T.consume(10), T.turn('journal', 10),
  T.si(11, 10), T.consume(12), T.consume(13), T.sample(11, 0),
  ...s2Wins(10)]);
// `id:6, done:9, fire:7, sample:11:0`: id, attach, outcome, timeout.
const K4_OUTCOME_FIRST_E = [idOf(6), ATTACH_K4, N(9, ok('done')), S(),
  N(7, ok()), N(11, ok(0))];
const K4_OUTCOME_HEAD = [T.consume(8), T.ii(9, 8, 'f0'), T.consume(10),
  T.turn('journal', 10), T.si(11, 10), T.consume(12), T.consume(13),
  T.sample(11, 0)];
const K4_OUTCOME_FIRST = k4(K4_OUTCOME_FIRST_E, [...K4_OUTCOME_HEAD,
  T.deliver('c1', ok('done'), 10), T.interrupt('f0', 'race', 10),
  T.release('s2', 'race', 10), T.exit('cancelled'), LOCAL()]);
// `fire:7, sample:9:0`: the send's id is never consumed; no attach (M10),
// and no cancel: the send is a compensation.
const K4_NO_ID = k4([N(7, ok()), S(), N(9, ok(0))],
  [T.consume(8), T.turn('journal', 8), T.si(9, 8), T.consume(10),
    T.sample(9, 0), ...s2Wins(8)]);
// Must fail H3: K4_NO_ID with the compensation's id consumed after its
// legal race release. Nothing is owed (M10, C27), yet an attach (STALE
// ATTACH) or the executor's cancel (COMP_CANCEL) follows.
const k4StaleId = (cmd, issued) => afterEnded(K4,
  [...K4_E, N(7, ok()), S(), N(9, ok(0)), idOf(6), cmd],
  [...K4_HEAD, T.consume(8), T.turn('journal', 8), T.si(9, 8), T.consume(10),
    T.sample(9, 0), ...s2Wins(8).slice(0, 3), T.consume(11), issued],
  { children: [sendChild(6, 'inv:3')] });
const STALE_ATTACH = k4StaleId(ATTACH_K4, T.ii(12, 11, 'f0'));
const COMP_CANCEL = k4StaleId(CC(6, 'executor'), T.ii(12, 11));

// Must fail S14(d). The attach's result is consumed first, with no earlier
// cause queued: its turn applies its sample and the root exits without
// delivering it; or its fiber releases c1 only after the result reached
// the head of the queue.
const OUTCOME_FIRST_LOST = k4(K4_OUTCOME_FIRST_E,
  [...K4_OUTCOME_HEAD, T.exit('cancelled'), LOCAL()]);
const RELEASED_AFTER_HEAD = k4(K4_OUTCOME_FIRST_E, [...K4_OUTCOME_HEAD,
  T.interrupt('f0', 'race', 10), T.release('c1', 'race', 10),
  T.exit('cancelled'), LOCAL()]);
// The timeout's turn runs first, but f0 releases s2, not c1, and keeps
// waiting for c1, whose outcome is then dropped.
const OWN_FIBER_OTHER_OP = edit(K4_TIMEOUT_FIRST, (h) => {
  h.attempts[1].trace.find((e) => e.t === 'release' && e.op === 'c1')
    .op = 's2';
});
// RELEASED_AFTER_HEAD with the outcome's turn and its sample left out.
const RELEASED_NO_TURN = k4([idOf(6), ATTACH_K4, N(9, ok('done')),
  N(7, ok())], [T.consume(8), T.ii(9, 8, 'f0'), T.consume(10), T.consume(11),
  T.interrupt('f0', 'race', 11), T.release('c1', 'race', 11),
  T.exit('cancelled'), LOCAL()]);
// K4_TIMEOUT_FIRST with a cancel signal consumed after the timeout's
// delivery and before c1's release: the race resumed, so the timeout's
// turn had ended. Labelled with the timeout's turn, the release lies
// outside the work it names (H1); labelled with the later entry, it no
// longer excuses the outcome (S14(d) clause 2).
const consumeBeforeRelease = (turn) => k4([N(7, ok()), S(), idOf(6),
  ATTACH_K4, N(11, ok('done')), N(9, ok(0)), X()],
[T.consume(8), T.turn('journal', 8), T.si(9, 8), T.consume(10),
  T.ii(11, 10, 'f0'), T.consume(12), T.consume(13), T.sample(9, 0),
  T.deliver('s2', ok(), 8), T.consume(14), T.interrupt('f0', 'race', turn),
  T.release('c1', 'race', turn), T.exit('cancelled'), LOCAL()]);
const CONSUME_BEFORE_RELEASE = consumeBeforeRelease(8);
const CONSUME_BEFORE_RELEASE_LATER = consumeBeforeRelease(14);
// Must fail H6 and S14(d): K4_OUTCOME_FIRST's outcome delivered, in R's turn
// with R's op and value, to f1, which does not hold c1; the attempt crashes
// right after, so nothing else in it can fail.
const WRONG_DELIVERY_FIBER = edit(k4(K4_OUTCOME_FIRST_E, [...K4_OUTCOME_HEAD,
  T.deliver('c1', ok('done'), 10, 'f1')]), (h) => {
  h.program.fibers.push({ id: 'f1', daemon: true, body: [ret] });
  const a = h.attempts[1];
  a.journalOut = a.journalOut.filter((e) => e.e !== 'output');
  a.end.kind = 'crashed';
  h.outcome = null;
});

// Must fail S14(d). s3's result is consumed before the attach's, and its
// turn delivers s3 to the daemon f1, which releases s4. The finalizer is
// still awaiting c1, yet the root exits without its outcome. Then the same
// with f1 releasing c1, which it does not hold (H4 too).
const OTHER_FIBER_PROGRAM = prog([{ s: 'fork', fiber: 'f1' },
  { s: 'sleep', op: 's1', ms: 1 },
  { s: 'ensuring', body: [{ s: 'await', op: 's1' }],
    finalizer: [{ s: 'call', op: 'c1', result: 'ok' },
      { s: 'await', op: 'c1' }] }],
[{ s: 'sleep', op: 's3', ms: 1 }, { s: 'sleep', op: 's4', ms: 2 },
  { s: 'race', ops: ['s3', 's4'] }], true);
const otherFiber = (release) => hist(OTHER_FIBER_PROGRAM, [att({
  journalOut: J(S(), X(), N(0, ok(0)), sleepOf('s1'), sleepOf('s3'),
    sleepOf('s4', 2), S(), N(6, ok(0)), sendOf('c1', 'inv:5'), N(4, ok()),
    S(), idOf(8), attachOf('c1', 'inv:5'), N(12, ok('done')), N(10, ok(0)),
    O('cancelled')),
  trace: [T.turn('first'), T.si(0, 'first'), T.consume(1), T.consume(2),
    T.sample(0, 0), T.fi(3, 'first'), T.fi(4, 'first', 'f1'),
    T.fi(5, 'first', 'f1'), ...jturn(1, 6, 7, 0),
    T.interrupt('f0', 'cancel', 1), T.release('s1', 'interrupt', 1),
    T.fi(8, 1), T.consume(9), T.turn('journal', 9), T.si(10, 9),
    T.consume(11), T.ii(12, 11, 'f0'), T.consume(13), T.consume(14),
    T.sample(10, 0), T.deliver('s3', ok(), 9, 'f1'),
    T.interrupt('f1', 'race', 9), release, T.exit('cancelled'), LOCAL()],
})], 'cancelled', [sendChild(8, 'inv:5', { attempt: 0 })]);
const OTHER_FIBER_RELEASES = otherFiber(T.release('s4', 'race', 9, 'f1'));
const OTHER_FIBER_RELEASES_C1 = otherFiber(T.release('c1', 'race', 9, 'f1'));

// #62, the cut attempt: f0 `[fork f1, sleep s1 1ms, ensuring {await s1}
// {call c1 ok, await c1}]`, f1 `[call c2 ok, await c2]`, path `cancel,
// sample:0:0, ended, sample:5:0, id:7, done:9, <cut>`. K1 interrupts the
// root only; f1 would be interrupted (exit) when the root's body ends,
// which the cut comes before, so f1 keeps c2.
const K9_FINALIZER = [{ s: 'call', op: 'c1', result: 'ok' },
  { s: 'await', op: 'c1' }];
const k9Program = (finalizer) => prog([{ s: 'fork', fiber: 'f1' },
  { s: 'sleep', op: 's1', ms: 1 },
  { s: 'ensuring', body: [{ s: 'await', op: 's1' }], finalizer }],
[{ s: 'call', op: 'c2', result: 'ok' }, { s: 'await', op: 'c2' }]);
const K9 = k9Program(K9_FINALIZER);
const K9_E0 = [S(), X(), N(0, ok(0)), sleepOf('s1'), sendOf('c2', 'inv:2'),
  S()];
const K9_T0 = [T.turn('first'), T.si(0, 'first'), T.consume(1), T.consume(2),
  T.sample(0, 0), T.fi(3, 'first'), T.fi(4, 'first', 'f1')];
const K9_E1 = [...K9_E0, N(5, ok(0)), sendOf('c1', 'inv:4'), idOf(7),
  attachOf('c1', 'inv:4'), N(9, ok('done')), S()];
const K9_T1 = [...K9_T0, ...jturn(1, 5, 6, 0), T.interrupt('f0', 'cancel', 1),
  T.release('s1', 'interrupt', 1), T.fi(7, 1), T.consume(8),
  T.ii(9, 8, 'f0'), T.consume(10), T.turn('journal', 10), T.si(11, 10)];
const cutK9 = (kind, entries = [], tail = [], program = K9) => {
  const trace = [...K9_T1, ...tail];
  const killed = kind === 'killed';
  return hist(program, [att({ journalOut: J(...K9_E0),
    trace: [...K9_T0, T.turn('journal', 1), T.si(5, 1)],
    end: { kind: 'ended', at: 8 } }),
  att({ n: 1, journalIn: J(...K9_E0), journalOut: J(...K9_E1, ...entries),
    trace, end: { kind, at: trace.length - 1 } })], null,
  [sendChild(4, 'inv:2', { attempt: 0, killed }),
    sendChild(7, 'inv:4', { killed })]);
};
const CUT_KILLED = cutK9('killed');
const CUT_CRASHED = cutK9('crashed');
const CUT_ENDED = cutK9('ended');
// The attempt stops in R's turn's work, after its sample, before the
// delivery (ruling 16): S14(d) clause 4 and H6 accept it.
const CUT_AFTER_OWN_SAMPLE = cutK9('killed', [N(11, ok(0))],
  [T.consume(12), T.sample(11, 0)]);
// Must fail S14(d): the work moves visibly past R's turn (the race consumes
// f1's id, which owes an attach; the kill comes right after that consume,
// which excuses it) without delivering R.
const PAST_OWN_SAMPLE = [[N(11, ok(0)), idOf(4)],
  [T.consume(12), T.sample(11, 0), T.consume(13)]];
const CUT_PAST_OWN_SAMPLE = cutK9('killed', ...PAST_OWN_SAMPLE);
// Must fail S14(d): the same, with the finalizer's call and await inside an
// uninterruptible region and f0 interrupted after the send. S14(d) ignores
// interrupts: only a release shows that a fiber stopped waiting.
const INTERRUPTED_STILL_AWAITING = edit(cutK9('killed', ...PAST_OWN_SAMPLE,
  k9Program([{ s: 'uninterruptible', body: K9_FINALIZER }])), (h) => {
  const a = h.attempts[1];
  const send = a.trace.findIndex((e) => e.t === 'issue' && e.cmdIdx === 7);
  a.trace.splice(send + 1, 0, T.interrupt('f0', 'timeout', 1));
  a.end.at += 1;
});
// Must fail H5: K1 interrupts f1 too, which then releases c2.
const CANCEL_INTERRUPTS_CHILD = edit(CUT_KILLED, (h) => {
  const a = h.attempts[1];
  const k = a.trace.findIndex((e) => e.t === 'interrupt');
  a.trace.splice(k + 1, 0, T.interrupt('f1', 'cancel', 1),
    T.release('c2', 'interrupt', 1, 'f1'));
  a.end.at += 2;
});

// A daemon's compensation (finding 4, ruling 11): f0 `[fork f1, ensuring
// {sleep s1, await s1} {sleep s3, await s3}, return]`, daemon f1 `[sleep
// s2, await s2, call c1, await c1]`. K1 interrupts the root; f1's send
// in s2's later turn is a compensation; its result R (16) is consumed while
// s3's turn waits for its sample and is still queued when the root exits;
// closing interrupts f1, which releases c1. No executor cancel follows.
const daemonComp = (daemon) => prog([{ s: 'fork', fiber: 'f1' },
  { s: 'ensuring',
    body: [{ s: 'sleep', op: 's1', ms: 1 }, { s: 'await', op: 's1' }],
    finalizer: [{ s: 'sleep', op: 's3', ms: 1 }, { s: 'await', op: 's3' }] },
  ret],
[{ s: 'sleep', op: 's2', ms: 1 }, { s: 'await', op: 's2' },
  { s: 'call', op: 'c1', result: 'ok' }, { s: 'await', op: 'c1' }], daemon);
const DC_E = [S(), N(0, ok(0)), sleepOf('s1'), sleepOf('s2'), X(), S(),
  N(5, ok(0)), sleepOf('s3'), N(3, ok()), S(), N(9, ok(1)),
  sendOf('c1', 'inv:6'), idOf(11), attachOf('c1', 'inv:6')];
const DC_HEAD = [...first(), T.fi(2, 'first'), T.fi(3, 'first', 'f1'),
  T.consume(4), ...jturn(4, 5, 6, 0), T.interrupt('f0', 'cancel', 4),
  T.release('s1', 'interrupt', 4), T.fi(7, 4), T.consume(8),
  ...jturn(8, 9, 10, 1), T.deliver('s2', ok(), 8, 'f1'), T.fi(11, 8, 'f1'),
  T.consume(12), T.ii(13, 12, 'f1')];
const DC_CLOSING = [T.exit('cancelled'), LOCAL(),
  T.interrupt('f1', 'closing', 'local'),
  T.release('c1', 'interrupt', 'local', 'f1')];
const daemonCompHist = (daemon, entries, tail) => hist(daemonComp(daemon),
  [att({ journalOut: J(...DC_E, ...entries, O('cancelled')),
    trace: [...DC_HEAD, ...tail, ...DC_CLOSING] })],
  'cancelled', [sendChild(11, 'inv:6', { attempt: 0 })]);
const DC_QUEUED = [[N(7, ok()), S(), N(13, ok('done')), N(15, ok(1))],
  [T.consume(14), T.turn('journal', 14), T.si(15, 14), T.consume(16),
    T.consume(17), T.sample(15, 1), T.deliver('s3', ok(), 14)]];
const DAEMON_COMP_AT_CLOSING = daemonCompHist(true, ...DC_QUEUED);
// Must fail S14(d) clause 3: the same, with f1 not a daemon.
const DAEMON_COMP_NOT_DAEMON = daemonCompHist(false, ...DC_QUEUED);
// Must fail S14(d) clause 3: R (14) is consumed before s3's completion (15),
// and s3's turn, above R, begins before the root exits.
const DAEMON_COMP_TURN_ABOVE = daemonCompHist(true,
  [N(13, ok('done')), N(7, ok()), S(), N(16, ok(1))],
  [T.consume(14), T.consume(15), T.turn('journal', 15), T.si(16, 15),
    T.consume(17), T.sample(16, 1), T.deliver('s3', ok(), 15)]);

// finding 3 (and ruling 15): CANCEL_PROGRAM with a daemon f1 whose run
// fails retryably. The compensation's result R (10) gets its turn; the
// freeze comes while R's sample is pending, or after it is applied and
// before the delivery: a done, a retryable settle, then the freeze.
const FROZEN_PROGRAM = prog([{ s: 'fork', fiber: 'f1' },
  ...CANCEL_PROGRAM.fibers[0].body],
[{ s: 'run', op: 'r1', behaviour: 'retryable' }, { s: 'await', op: 'r1' }],
true);
const FROZEN_E = [S(), N(0, ok(0)), sleepOf('s1', 2), C('run', 'r1'), X(),
  S(), N(5, ok(0)), sendOf('c1', 'inv:4'), idOf(7), attachOf('c1', 'inv:4'),
  N(9, ok('done')), S()];
const FROZEN_HEAD = [...first(), T.fi(2, 'first'), T.fi(3, 'first', 'f1'),
  T.wrapper('r1', 3), T.enter('r1', 3), T.consume(4), ...jturn(4, 5, 6, 0),
  T.interrupt('f0', 'cancel', 4), T.release('s1', 'interrupt', 4), T.fi(7, 4),
  T.consume(8), T.ii(9, 8, 'f0'), T.consume(10), T.turn('journal', 10),
  T.si(11, 10)];
const R1_FAILS = [T.done('r1', 3, 'retryable'), T.settle('r1', 3, 'retryable'),
  T.freeze(), T.propose('r1', 3, 'retryable')];
const frozenComp = (entries, tail) => hist(FROZEN_PROGRAM, [one({
  journalOut: J(...FROZEN_E, ...entries), trace: [...FROZEN_HEAD, ...tail],
  effects: [eff('r1', 'retryable')] }, 'retry')], null,
[sendChild(7, 'inv:4', { attempt: 0 })]);
const FREEZE_BEFORE_R_SAMPLE = frozenComp([], R1_FAILS);
const FREEZE_IN_R_WORK = frozenComp([N(11, ok(0))],
  [T.consume(12), T.sample(11, 0), ...R1_FAILS]);

// N5: R consumed while K2's sample is pending; the attempt suspends.
const R_WHILE_SAMPLE_PENDING = hist(CANCEL_PROGRAM, [one({
  journalOut: J(...CANCEL_HEAD_J, X(), S(), N(8, ok('done'))),
  trace: [...CANCEL_HEAD_T, T.consume(9), T.turn('journal', 9), T.si(10, 9),
    T.consume(11)] }, 'suspended')], null, COMP_CHILD);
// C7, must fail S14(d): R consumed with no turn and no sample pending, while
// f0 still holds c1; the attempt suspends.
const R_SUSPENDED_NO_TURN = afterEnded(FIN_SEND_PROGRAM,
  [...FIN_E, N(11, ok('done'))], [...FIN_T, T.consume(12)], FIN_CHILD);
// pair for F3: R's turn applies its sample, and the attempt suspends
// without delivering R (H6 and S14(d)).
const R_APPLIED_SUSPENDS = hist(FROZEN_PROGRAM, [one({
  journalOut: J(...FROZEN_E, N(11, ok(0))),
  trace: [...FROZEN_HEAD, T.consume(12), T.sample(11, 0)],
  effects: [eff('r1', null)] }, 'suspended')], null,
[sendChild(7, 'inv:4', { attempt: 0 })]);

// --------------------------------------- Appendix A's review histories

// finding 1: a run with a deadline whose result is consumed first; the
// deadline sleep is no operation, so nothing holds it at Output.
const DEADLINE2 = prog([{ s: 'run', op: 'r1', behaviour: 'ok', deadline: 2 },
  { s: 'await', op: 'r1' }, ret]);
const RUN_DEADLINE_OUTPUT = hist(DEADLINE2, [one({
  journalOut: J(S(), N(0, ok(0)), C('run', 'r1'),
    C('sleep', 'deadline', { ms: 2 }), N(2, ok('v')), S(), N(5, ok(1)),
    O('success')),
  trace: [...first(), T.fi(2, 'first'), T.di(3, 2), T.consume(4),
    ...jturn(4, 5, 6, 1), T.deliver('r1', ok('v'), 4), T.exit('success'),
    LOCAL()],
  effects: [eff('r1', 'ok')] })], 'success');
// Must fail H2: the same run issued with no deadline sleep at all.
const RUN_WITHOUT_DEADLINE = hist(DEADLINE2, [one({
  journalOut: J(S(), N(0, ok(0)), C('run', 'r1'), N(2, ok('v')), S(),
    N(4, ok(1)), O('success')),
  trace: [...first(), T.fi(2, 'first'), T.consume(3), ...jturn(3, 4, 5, 1),
    T.deliver('r1', ok('v'), 3), T.exit('success'), LOCAL()],
  effects: [eff('r1', 'ok')] })], 'success');
// 3f0cf20: a run whose deadline is at least the inactivity limit is refused
// before it is issued: no run, no deadline sleep, a defect.
const DEADLINE_REFUSED = hist(DEADLINE2, [one({
  journalOut: J(S(), N(0, ok(0)), O('defect')),
  trace: [...first(), T.exit('defect'), LOCAL()] })], 'defect');

// finding 1: two runs with different deadlines; each deadline sleep names
// its own run. The control swaps the two `run` fields (H1).
const TWO_DEADLINES = hist(prog([
  { s: 'run', op: 'r1', behaviour: 'ok', deadline: 1 },
  { s: 'run', op: 'r2', behaviour: 'ok', deadline: 2 },
  { s: 'await', op: 'r1' }, { s: 'await', op: 'r2' }, ret]), [one({
  journalOut: J(S(), N(0, ok(0)), C('run', 'r1'),
    C('sleep', 'deadline', { ms: 1 }), C('run', 'r2'),
    C('sleep', 'deadline', { ms: 2 }), N(2, ok('a')), N(4, ok('b')), S(),
    N(8, ok(1)), S(), N(10, ok(2)), O('success')),
  trace: [...first(), T.fi(2, 'first'), T.di(3, 2), T.fi(4, 'first'),
    T.di(5, 4), T.consume(6), T.turn('journal', 6), T.si(8, 6), T.consume(7),
    T.consume(9), T.sample(8, 1), T.deliver('r1', ok('a'), 6),
    ...jturn(7, 10, 11, 2), T.deliver('r2', ok('b'), 7), T.exit('success'),
    LOCAL()],
  effects: [eff('r1', 'ok'), eff('r2', 'ok')] })], 'success');
const TWO_DEADLINES_SWAPPED = edit(TWO_DEADLINES, (h) => {
  const t = h.attempts[0].trace;
  t[5].cause = byD(4);
  t[7].cause = byD(2);
});

// finding 2: the root returns while non-daemon f1 awaits c1 inside a region:
// f1's exit interrupt takes effect where the region ends; the root's exit
// is reported in c1's turn, once f1 has ended.
const REGION_AT_RETURN = hist(prog([{ s: 'fork', fiber: 'f1' }, ret],
  [{ s: 'call', op: 'c1', result: 'ok' },
    { s: 'uninterruptible', body: [{ s: 'await', op: 'c1' }] }]), [one({
  journalOut: J(S(), N(0, ok(0)), callOf('c1'), idOf(2), N(2, ok('v')), S(),
    N(5, ok(1)), O('success')),
  trace: [...first(), T.fi(2, 'first', 'f1'),
    T.interrupt('f1', 'exit', 'first'), T.consume(3), T.consume(4),
    ...jturn(4, 5, 6, 1), T.deliver('c1', ok('v'), 4, 'f1'),
    T.exit('success'), LOCAL()] })], 'success', [callChild(2)]);

// finding 5, must fail H3 and S15: the root releases c1 by `race` before its
// id arrives, and Output is written with c1 never cancelled. The id is left
// unrecorded, so only the output rule decides.
const RACE_NO_CANCEL = hist(prog([{ s: 'call', op: 'c1', result: 'ok' },
  { s: 'sleep', op: 's1', ms: 0 }, { s: 'race', ops: ['c1', 's1'] }, ret]),
[one({
  journalOut: J(S(), N(0, ok(0)), callOf('c1'), sleepOf('s1', 0),
    N(3, ok()), S(), N(5, ok(0)), O('success')),
  trace: [...first(), T.fi(2, 'first'), T.fi(3, 'first'), T.consume(4),
    ...jturn(4, 5, 6, 0), T.deliver('s1', ok(), 4),
    T.interrupt('f0', 'race', 4), T.release('c1', 'race', 4),
    T.exit('success'), LOCAL()] })], 'success', [callChild(2)]);

// finding 7, must fail H4: f1 releases c1 with cause `interrupt` inside the
// region that issued and awaits it.
const REGION_RELEASE = hist(prog([{ s: 'fork', fiber: 'f1' }, ret],
  [{ s: 'uninterruptible', body: [{ s: 'call', op: 'c1', result: 'ok' },
    { s: 'await', op: 'c1' }] }]), [one({
  journalOut: J(S(), N(0, ok(0)), callOf('c1')),
  trace: [...first(), T.fi(2, 'first', 'f1'),
    T.interrupt('f1', 'exit', 'first'),
    T.release('c1', 'interrupt', 'first', 'f1')] }, 'suspended')], null,
[callChild(2)]);

// finding 8, must fail H5: the root interrupted with `timeout` in c1's 409
// turn.
const TIMEOUT_IN_409 = insertAt(CALL409, 12,
  [T.interrupt('f0', 'timeout', 4)], 0);

// finding 10: a daemon alive at the root's exit; closing interrupts it in
// its local turn and it releases its sleep.
const DAEMON_SLEEP = prog([{ s: 'fork', fiber: 'f1' }, ret],
  [{ s: 'sleep', op: 's1', ms: 1 }, { s: 'await', op: 's1' }], true);
const DAEMON_AT_CLOSING = hist(DAEMON_SLEEP, [one({
  journalOut: J(S(), N(0, ok(0)), sleepOf('s1'), O('success')),
  trace: [...first(), T.fi(2, 'first', 'f1'), T.exit('success'), LOCAL(),
    T.interrupt('f1', 'closing', 'local'),
    T.release('s1', 'interrupt', 'local', 'f1')] })], 'success');

// finding 12: a cancel signal, then a crash or the freeze before K1's
// sample is applied.
const SLEEP1 = prog([{ s: 'sleep', op: 's1', ms: 1 }, { s: 'await', op: 's1' },
  ret]);
const CANCEL_THEN_CRASH = hist(SLEEP1, [one({
  journalOut: J(S(), N(0, ok(0)), sleepOf('s1'), X(), S()),
  trace: [...first(), T.fi(2, 'first'), T.consume(3), T.turn('journal', 3),
    T.si(4, 3)] }, 'crashed')]);
const CANCEL_THEN_FREEZE = hist(prog([
  { s: 'run', op: 'r1', behaviour: 'retryable' },
  { s: 'sleep', op: 's1', ms: 1 }, { s: 'await', op: 's1' },
  { s: 'await', op: 'r1' }, ret]), [one({
  journalOut: J(S(), N(0, ok(0)), C('run', 'r1'), sleepOf('s1'), X(), S()),
  trace: [...first(), T.fi(2, 'first'), T.fi(3, 'first'), T.wrapper('r1', 2),
    T.enter('r1', 2), T.consume(4), T.turn('journal', 4), T.si(5, 4),
    T.done('r1', 2, 'retryable'), T.settle('r1', 2, 'retryable'), T.freeze(),
    T.propose('r1', 2, 'retryable')],
  effects: [eff('r1', 'retryable')] }, 'retry')]);
// second look: K1's sample applied, then a crash before the root's
// interrupt.
const K1_APPLIED_CRASH = edit(CUT_AFTER_SAMPLE, (h) => {
  h.attempts[0].end.kind = 'crashed';
});

// finding 16: the attempt ends while a journal turn's sample is pending.
// finding 17, must fail H6: the same with the sample applied and nothing
// delivered.
const PENDING_J = [S(), N(0, ok(0)), sleepOf('s1'), N(2, ok()), S()];
const PENDING_T = [...first(), T.fi(2, 'first'), T.consume(3),
  T.turn('journal', 3), T.si(4, 3)];
const PENDING_SAMPLE_END = hist(SLEEP1, [one({ journalOut: J(...PENDING_J),
  trace: PENDING_T }, 'suspended')]);
const APPLIED_NO_DELIVERY = hist(SLEEP1, [one({
  journalOut: J(...PENDING_J, N(4, ok(1))),
  trace: [...PENDING_T, T.consume(5), T.sample(4, 1)] }, 'suspended')]);

// second look, 3f0cf20: a daemon's start refused at closing. f1 runs its
// region after closing's interrupt and its sleep is refused: a violation,
// no issue, no delivery. Then the same with the defect delivered (H6), the
// refusal in the latching turn's work after `rootExit` (pass), and a
// refusal that is itself the latch (H6).
const REFUSE_PROGRAM = prog([{ s: 'fork', fiber: 'f1' }, ret],
  [{ s: 'uninterruptible', body: [{ s: 'sleep', op: 's1', ms: 1 },
    { s: 'await', op: 's1' }] }], true);
const refused = (trace) => hist(REFUSE_PROGRAM, [one({
  journalOut: J(S(), N(0, ok(0)), O('defect')), trace })], 'defect');
const REFUSED_AT_CLOSING = refused([...first(), T.exit('success'), LOCAL(),
  T.interrupt('f1', 'closing', 'local'), T.violation('refusedAtClosing')]);
const REFUSED_THEN_DELIVERED = refused([...first(), T.exit('success'),
  LOCAL(), T.interrupt('f1', 'closing', 'local'),
  T.violation('refusedAtClosing'),
  T.deliver('s1', { terminal: 'defect' }, 'local', 'f1')]);
const REFUSED_IN_LATCHING_TURN = refused([...first(), T.exit('success'),
  T.violation('refusedAtClosing'), LOCAL(),
  T.interrupt('f1', 'closing', 'local')]);
const REFUSED_EARLY = refused([...first(), T.violation('refusedAtClosing'),
  T.exit('defect'), LOCAL()]);
// Ruling 20, must fail H6: in the latching turn's work after the latch, an
// ordinary result delivered (a violation latches before the delivery), and
// a declared start issued (after `rootExit`).
const LATCH_THEN_DELIVER = hist(prog([{ s: 'sleep', op: 's1', ms: 0 },
  { s: 'await', op: 's1' }, ret]), [one({
  journalOut: J(S(), N(0, ok(0)), sleepOf('s1', 0), N(2, ok()), S(),
    N(4, ok(0))),
  trace: [...first(), T.fi(2, 'first'), T.consume(3), ...jturn(3, 4, 5, 0),
    T.violation('other'), T.deliver('s1', ok(), 3)] }, 'crashed')]);
const LATCH_THEN_START = hist(DAEMON_SLEEP, [one({
  journalOut: J(S(), N(0, ok(0)), sleepOf('s1'), O('success')),
  trace: [...first(), T.exit('success'), T.fi(2, 'first', 'f1'), LOCAL(),
    T.interrupt('f1', 'closing', 'local'),
    T.release('s1', 'interrupt', 'local', 'f1')] })], 'success');

// N1: `[call c1, sleep s1 0, sleep s2 1, race [s1, s2], await c1, return]`.
// s1 wins in its turn; c1 stays held and is delivered later. The negative
// also releases c1 by `interrupt` in s1's turn, which a race loss does not
// allow (H4), and the executor cancels c1.
const N1_PROGRAM = prog([{ s: 'call', op: 'c1', result: 'ok' },
  { s: 'sleep', op: 's1', ms: 0 }, { s: 'sleep', op: 's2', ms: 1 },
  { s: 'race', ops: ['s1', 's2'] }, { s: 'await', op: 'c1' }, ret]);
const N1_E = [S(), N(0, ok(0)), callOf('c1'), sleepOf('s1', 0), sleepOf('s2'),
  N(3, ok()), S(), N(6, ok(0)), idOf(2)];
const N1_HEAD = [...first(), T.fi(2, 'first'), T.fi(3, 'first'),
  T.fi(4, 'first'), T.consume(5), ...jturn(5, 6, 7, 0),
  T.deliver('s1', ok(), 5), T.interrupt('f0', 'race', 5),
  T.release('s2', 'race', 5)];
const RACE_KEEPS_CALL = hist(N1_PROGRAM, [one({
  journalOut: J(...N1_E, N(2, ok('v')), S(), N(10, ok(1)), O('success')),
  trace: [...N1_HEAD, T.consume(8), T.consume(9), ...jturn(9, 10, 11, 1),
    T.deliver('c1', ok('v'), 9), T.exit('success'), LOCAL()] })], 'success',
[callChild(2)]);
const RACE_RELEASES_CALL = hist(N1_PROGRAM, [one({
  journalOut: J(...N1_E, CC(2, 'executor')),
  trace: [...N1_HEAD, T.release('c1', 'interrupt', 5), T.consume(8),
    T.ii(9, 8)] }, 'suspended')], null, [callChild(2, { cancelled: true })]);

// N2: `f0: [fork f1, return]`, non-daemon `f1: [call c1, uninterruptible
// {await c1}]`. The root's body ends at once (f1's exit interrupt), a cancel
// is consumed before the root's exit is reported, and K1 interrupts
// nothing (ruling 6, revised); the root's own outcome is reported. The
// negative interrupts the root in K1's work (H5, S13 part 1).
const N2_PROGRAM = prog([{ s: 'fork', fiber: 'f1' }, ret],
  [{ s: 'call', op: 'c1', result: 'ok' },
    { s: 'uninterruptible', body: [{ s: 'await', op: 'c1' }] }]);
const exitBeforeK1 = (k1) => hist(N2_PROGRAM, [one({
  journalOut: J(S(), N(0, ok(0)), callOf('c1'), X(), S(), N(4, ok(0)),
    idOf(2), N(2, ok('v')), S(), N(8, ok(1)), O('success')),
  trace: [...first(), T.fi(2, 'first', 'f1'),
    T.interrupt('f1', 'exit', 'first'), T.consume(3), ...jturn(3, 4, 5, 0),
    ...k1, T.consume(6), T.consume(7), ...jturn(7, 8, 9, 1),
    T.deliver('c1', ok('v'), 7, 'f1'), T.exit('success'), LOCAL()] })],
'success', [callChild(2)]);
const EXIT_BEFORE_K1 = exitBeforeK1([]);
const CANCEL_AFTER_EXIT = exitBeforeK1([T.interrupt('f0', 'cancel', 3)]);

// N3: daemon `f1: [call c1, sleep s1 1, await s1]`, the root returns.
// Closing interrupts f1, which releases s1 (interrupt) and then c1 (exit);
// c1's cancel follows its id. Must fail: closing never interrupts f1 (H5);
// f1 is interrupted but Output comes before its releases (C1, H4); closing's
// local turn left out altogether (D1, H1).
const N3_PROGRAM = prog([{ s: 'fork', fiber: 'f1' }, ret],
  [{ s: 'call', op: 'c1', result: 'ok' }, { s: 'sleep', op: 's1', ms: 1 },
    { s: 'await', op: 's1' }], true);
const N3_J = [S(), N(0, ok(0)), callOf('c1'), sleepOf('s1')];
const N3_HEAD = [...first(), T.fi(2, 'first', 'f1'), T.fi(3, 'first', 'f1'),
  T.exit('success')];
const n3 = (tail, extra = [], cancelled = false) => hist(N3_PROGRAM, [one({
  journalOut: J(...N3_J, ...extra, O('success')),
  trace: [...N3_HEAD, ...tail] })], 'success',
[callChild(2, { cancelled })]);
const CLOSING_RELEASES = n3([LOCAL(), T.interrupt('f1', 'closing', 'local'),
  T.release('s1', 'interrupt', 'local', 'f1'),
  T.release('c1', 'exit', 'local', 'f1'), T.consume(4), T.ii(5, 4)],
[idOf(2), CC(2, 'executor')], true);
const NO_CLOSING_INTERRUPT = n3([LOCAL()]);
const OUTPUT_BEFORE_RELEASES = n3([LOCAL(),
  T.interrupt('f1', 'closing', 'local')]);
const NO_LOCAL_TURN = n3([]);

// C2: `f0: [call c1, call c2, ensuring {uninterruptible {await c1}} {sleep
// s1 0, await s1}, return]`. K1 interrupts f0 inside the region; after c1's
// delivery the finalizer runs, then f0's body ends and releases c2 (exit);
// c2's id was recorded before K1, so the release owes the executor's cancel
// in the same turn's work. The negative releases c2 before the finalizer
// runs: f0 then issues s1 after its exit release (H4).
const C2_PROGRAM = prog([{ s: 'call', op: 'c1', result: 'ok' },
  { s: 'call', op: 'c2', result: 'ok' },
  { s: 'ensuring',
    body: [{ s: 'uninterruptible', body: [{ s: 'await', op: 'c1' }] }],
    finalizer: [{ s: 'sleep', op: 's1', ms: 0 }, { s: 'await', op: 's1' }] },
  ret]);
const C2_E = [S(), N(0, ok(0)), callOf('c1'), callOf('c2'), idOf(3), X(), S(),
  N(6, ok(0)), N(2, ok('a')), S(), N(9, ok(1))];
const C2_HEAD = [...first(), T.fi(2, 'first'), T.fi(3, 'first'), T.consume(4),
  T.consume(5), ...jturn(5, 6, 7, 0), T.interrupt('f0', 'cancel', 5),
  T.consume(8), ...jturn(8, 9, 10, 1), T.deliver('c1', ok('a'), 8)];
const c2Hist = (entries, tail) => hist(C2_PROGRAM, [one({
  journalOut: J(...C2_E, ...entries, O('cancelled')),
  trace: [...C2_HEAD, ...tail, T.exit('cancelled'), LOCAL()] })],
'cancelled', [callChild(2), callChild(3, { cancelled: true })]);
const REGION_FINALIZER = c2Hist(
  [sleepOf('s1', 0), N(11, ok()), S(), N(13, ok(1)), CC(3, 'executor')],
  [T.fi(11, 8), T.consume(12), ...jturn(12, 13, 14, 1),
    T.deliver('s1', ok(), 12), T.release('c2', 'exit', 12), T.ri(15, 12)]);
const EXIT_BEFORE_FINALIZER = c2Hist(
  [CC(3, 'executor'), sleepOf('s1', 0), N(12, ok()), S(), N(14, ok(1))],
  [T.release('c2', 'exit', 8), T.ri(11, 8), T.fi(12, 8), T.consume(13),
    ...jturn(13, 14, 15, 1), T.deliver('s1', ok(), 13)]);

// C4: `[sleep s1 0, sleep s2 1, call c1, await c1, race [s1, s2], return]`.
// s1 is delivered in its turn while f0 awaits c1; in c1's turn f0 reaches
// the race, already won, and releases s2.
const EARLIER_WINNER = hist(prog([{ s: 'sleep', op: 's1', ms: 0 },
  { s: 'sleep', op: 's2', ms: 1 }, { s: 'call', op: 'c1', result: 'ok' },
  { s: 'await', op: 'c1' }, { s: 'race', ops: ['s1', 's2'] }, ret]), [one({
  journalOut: J(S(), N(0, ok(0)), sleepOf('s1', 0), sleepOf('s2'),
    callOf('c1'), N(2, ok()), S(), N(6, ok(0)), idOf(4), N(4, ok('v')), S(),
    N(10, ok(1)), O('success')),
  trace: [...first(), T.fi(2, 'first'), T.fi(3, 'first'), T.fi(4, 'first'),
    T.consume(5), ...jturn(5, 6, 7, 0), T.deliver('s1', ok(), 5),
    T.consume(8), T.consume(9), ...jturn(9, 10, 11, 1),
    T.deliver('c1', ok('v'), 9), T.interrupt('f0', 'race', 9),
    T.release('s2', 'race', 9), T.exit('success'), LOCAL()] })], 'success',
[callChild(4)]);

// D2: `[sleep a 0, sleep b 3, sleep c 0, sleep d 3, race [a, b], race [c,
// d], return]`; b and d are linked sleeps, so only their first links (2 ms)
// are issued. c is delivered first; in a's turn f0 settles both races, two
// interrupt-release pairs. The negative groups the same four events.
const D2_PROGRAM = prog([{ s: 'sleep', op: 'a', ms: 0 },
  { s: 'sleep', op: 'b', ms: 3 }, { s: 'sleep', op: 'c', ms: 0 },
  { s: 'sleep', op: 'd', ms: 3 }, { s: 'race', ops: ['a', 'b'] },
  { s: 'race', ops: ['c', 'd'] }, ret]);
const d2 = (pairs) => hist(D2_PROGRAM, [one({
  journalOut: J(S(), N(0, ok(0)), sleepOf('a', 0), sleepOf('b', 2),
    sleepOf('c', 0), sleepOf('d', 2), N(4, ok()), N(2, ok()), S(),
    N(8, ok(0)), S(), N(10, ok(0)), O('success')),
  trace: [...first(), T.fi(2, 'first'), T.fi(3, 'first'), T.fi(4, 'first'),
    T.fi(5, 'first'), T.consume(6), T.turn('journal', 6), T.si(8, 6),
    T.consume(7), T.consume(9), T.sample(8, 0), T.deliver('c', ok(), 6),
    ...jturn(7, 10, 11, 0), T.deliver('a', ok(), 7), ...pairs,
    T.exit('success'), LOCAL()] })], 'success');
const raceInt = () => T.interrupt('f0', 'race', 7);
const raceRel = (op) => T.release(op, 'race', 7);
const TWO_RACES = d2([raceInt(), raceRel('b'), raceInt(), raceRel('d')]);
const RACES_GROUPED = d2([raceInt(), raceInt(), raceRel('b'), raceRel('d')]);

// E2, must fail H1: a foreign resume in otherwise valid closing work.
const FOREIGN = hist(SLEEP1, [one({
  journalOut: J(S(), N(0, ok(0)), sleepOf('s1'), X(), S(), N(4, ok(0)),
    O('defect')),
  trace: [...first(), T.fi(2, 'first'), T.consume(3), ...jturn(3, 4, 5, 0),
    T.interrupt('f0', 'cancel', 3), T.release('s1', 'interrupt', 3),
    T.exit('cancelled'), LOCAL(), T.violation('foreign')] })], 'defect');

// N4 (ruling 19): a genuine mismatch whose last issue is a run with a
// deadline: the attempt ends before the deadline sleep. journalIn holds a
// different command at index 2. E10, must fail H1: the same end marked
// mismatch, with the journal holding the very command issued.
const DEADLINE1 = prog([{ s: 'run', op: 'r1', behaviour: 'ok', deadline: 1 },
  { s: 'await', op: 'r1' }, ret]);
const mismatchAt = (journalCmd) => {
  const journal = J(S(), N(0, ok(0)), journalCmd);
  const trace = [...first(),
    { ...T.fi(2, 'first'), cmd: { c: 'run', op: 'r1' } }];
  return hist(DEADLINE1, [att({ journalIn: journal, journalOut: journal,
    trace, end: { ...suspended(trace), detail: 'mismatch' } })]);
};
const GENUINE_MISMATCH = mismatchAt(C('run', 'r9'));
const FALSE_MISMATCH = mismatchAt(C('run', 'r1'));

// C6, must fail H1: a journal turn named after a deadline sleep's
// completion, its sample applied, then a crash.
const DEADLINE_TURN = hist(DEADLINE1, [one({
  journalOut: J(S(), N(0, ok(0)), C('run', 'r1'),
    C('sleep', 'deadline', { ms: 1 }), N(3, ok()), S(), N(5, ok(0))),
  trace: [...first(), T.fi(2, 'first'), T.di(3, 2), T.consume(4),
    ...jturn(4, 5, 6, 0)] }, 'crashed')]);

// N4: a freeze between a release and the `{ by: "release" }` cancel it
// owes (c1's id was recorded first); the attempt retries.
const N4F_PROGRAM = prog([{ s: 'call', op: 'c1', result: 'ok' },
  { s: 'run', op: 'r1', behaviour: 'retryable' },
  { s: 'sleep', op: 's1', ms: 0 }, { s: 'race', ops: ['c1', 's1'] },
  { s: 'await', op: 'r1' }, ret]);
const N4F_HEAD = [...first(), T.fi(2, 'first'), T.fi(3, 'first'),
  T.fi(4, 'first'), T.wrapper('r1', 3), T.enter('r1', 3)];
const R1_RETRY = [T.done('r1', 3, 'retryable'),
  T.settle('r1', 3, 'retryable'), T.freeze()];
const FREEZE_BEFORE_CANCEL = hist(N4F_PROGRAM, [one({
  journalOut: J(S(), N(0, ok(0)), callOf('c1'), C('run', 'r1'),
    sleepOf('s1', 0), idOf(2), N(4, ok()), S(), N(7, ok(0))),
  trace: [...N4F_HEAD, T.consume(5), T.consume(6), ...jturn(6, 7, 8, 0),
    T.deliver('s1', ok(), 6), T.interrupt('f0', 'race', 6),
    T.release('c1', 'race', 6), ...R1_RETRY, T.propose('r1', 3, 'retryable')],
  effects: [eff('r1', 'retryable')] }, 'retry')], null, [callChild(2)]);

// Ruling 13: an id consumed during the freeze owes nothing in that attempt
// (it is not recorded); the replay consumes it outside the freeze, when it
// owes the cancel of the call released before it.
const FROZEN_ID_J = J(S(), N(0, ok(0)), callOf('c1'), C('run', 'r1'),
  sleepOf('s1', 0), N(4, ok()), S(), N(6, ok(0)), idOf(2));
const FROZEN_ID_HEAD = [...N4F_HEAD, T.consume(5), ...jturn(5, 6, 7, 0),
  T.deliver('s1', ok(), 5), T.interrupt('f0', 'race', 5),
  T.release('c1', 'race', 5)];
const FROZEN_ID_REPLAY = hist(N4F_PROGRAM, [
  one({ journalOut: FROZEN_ID_J, trace: [...FROZEN_ID_HEAD, ...R1_RETRY,
    T.consume(8), T.propose('r1', 3, 'retryable')],
  effects: [eff('r1', 'retryable')] }, 'retry'),
  one({ n: 1, journalIn: FROZEN_ID_J,
    journalOut: [...FROZEN_ID_J, ...J(...Array(9).fill(null),
      CC(2, 'executor'), N(3, ok('v')), S(), N(11, ok(1)),
      O('success')).slice(9)],
    trace: [...FROZEN_ID_HEAD, T.consume(8), T.ii(9, 8),
      T.done('r1', 3, 'ok'), T.settle('r1', 3, 'ok'), T.propose('r1', 3, 'ok'),
      T.consume(10), ...jturn(10, 11, 12, 1), T.deliver('r1', ok('v'), 10),
      T.exit('success'), LOCAL()],
    effects: [eff('r1', 'ok', { attempt: 1 })] }),
], 'success', [callChild(2, { cancelled: true })]);

// N6, must fail H5: f1 interrupted with `exit` in the first turn, and s1
// later delivered to the root, whose body had therefore not ended.
const EARLY_EXIT = hist(prog([{ s: 'fork', fiber: 'f1' },
  { s: 'sleep', op: 's1', ms: 1 }, { s: 'await', op: 's1' }, ret],
[{ s: 'sleep', op: 's2', ms: 1 }, { s: 'await', op: 's2' }]), [one({
  journalOut: J(S(), N(0, ok(0)), sleepOf('s1'), sleepOf('s2'), N(2, ok()),
    S(), N(5, ok(1)), O('success')),
  trace: [...first(), T.fi(2, 'first'), T.fi(3, 'first', 'f1'),
    T.interrupt('f1', 'exit', 'first'),
    T.release('s2', 'interrupt', 'first', 'f1'), T.consume(4),
    ...jturn(4, 5, 6, 1), T.deliver('s1', ok(), 4), T.exit('success'),
    LOCAL()] })], 'success');

// N7, must fail H3 (interim): daemon `f1: [call c1, uninterruptible {await
// c1}]` blocked at closing, and the executor cancels c1 when its id comes.
const LIVE_OUT = { e: 'output', outcome: { kind: 'defect', detail: 'live' } };
const INTERIM_CANCEL = hist(prog([{ s: 'fork', fiber: 'f1' }, ret],
  [{ s: 'call', op: 'c1', result: 'ok' },
    { s: 'uninterruptible', body: [{ s: 'await', op: 'c1' }] }], true), [one({
  journalOut: J(S(), N(0, ok(0)), callOf('c1'), idOf(2), CC(2, 'executor'),
    LIVE_OUT),
  trace: [...first(), T.fi(2, 'first', 'f1'), T.exit('success'), LOCAL(),
    T.interrupt('f1', 'closing', 'local'), T.consume(3), T.ii(4, 3)] })],
'defect', [callChild(2, { cancelled: true })]);
// Ruling 14: a "live" Output after K1 interrupted the root. A daemon blocked
// in a region at closing makes it a Defect; S21 and S23 still want
// "cancelled", a known disagreement awaiting the owner's ruling.
const LIVE_AFTER_K1 = hist(prog([{ s: 'fork', fiber: 'f1' },
  { s: 'sleep', op: 's1', ms: 1 }, { s: 'await', op: 's1' }, ret],
[{ s: 'call', op: 'c1', result: 'ok' },
  { s: 'uninterruptible', body: [{ s: 'await', op: 'c1' }] }], true), [one({
  journalOut: J(S(), N(0, ok(0)), sleepOf('s1'), callOf('c1'), X(), S(),
    N(5, ok(0)), LIVE_OUT),
  trace: [...first(), T.fi(2, 'first'), T.fi(3, 'first', 'f1'), T.consume(4),
    ...jturn(4, 5, 6, 0), T.interrupt('f0', 'cancel', 4),
    T.release('s1', 'interrupt', 4), T.exit('cancelled'), LOCAL(),
    T.interrupt('f1', 'closing', 'local')] })], 'defect', [callChild(3)]);

// W7, must fail H1: a journal turn caused by an invocation id; a journal
// turn begun after `rootExit`; one begun after the first violation.
const ID_TURN = hist(prog([{ s: 'call', op: 'c1', result: 'ok' },
  { s: 'await', op: 'c1' }, ret]), [one({
  journalOut: J(S(), N(0, ok(0)), callOf('c1'), idOf(2), S(), N(4, ok(0))),
  trace: [...first(), T.fi(2, 'first'), T.consume(3), ...jturn(3, 4, 5, 0)] },
'crashed')], null, [callChild(2)]);
const turnAfterLatch = (latch) => hist(DAEMON_SLEEP, [one({
  journalOut: J(S(), N(0, ok(0)), sleepOf('s1'), N(2, ok()), S(),
    N(4, ok(0))),
  trace: [...first(), T.fi(2, 'first', 'f1'), latch, T.consume(3),
    ...jturn(3, 4, 5, 0)] }, 'crashed')]);
const TURN_AFTER_EXIT = turnAfterLatch(T.exit('success'));
const TURN_AFTER_VIOLATION = turnAfterLatch(T.violation('other'));

// 3f0cf20: a violation latches closing while non-daemon f1 holds a sleep;
// closing's local turn interrupts f0 and f1 (cause closing). The negative
// leaves f1 alone (H5).
const violationClosing = (tail) => hist(prog([{ s: 'fork', fiber: 'f1' },
  { s: 'sleep', op: 's0', ms: 1 }, { s: 'await', op: 's0' }, ret],
[{ s: 'sleep', op: 's1', ms: 1 }, { s: 'await', op: 's1' }]), [one({
  journalOut: J(S(), N(0, ok(0)), sleepOf('s0'), sleepOf('s1'), O('defect')),
  trace: [...first(), T.fi(2, 'first'), T.fi(3, 'first', 'f1'),
    T.violation('other'), LOCAL(), T.interrupt('f0', 'closing', 'local'),
    T.release('s0', 'interrupt', 'local'), ...tail] })], 'defect');
const VIOLATION_CLOSING = violationClosing([
  T.interrupt('f1', 'closing', 'local'),
  T.release('s1', 'interrupt', 'local', 'f1')]);
const VIOLATION_SKIPS_F1 = violationClosing([]);

// 3f0cf20, sleep links: CHAIN passes. Must fail: the link's turn delivers
// s1 (H6); the link issued before that turn's sample (H1); the second
// link's ms 2, so the links add up to 4 (H2); the sleep not split (H2); no
// next link (H2); two next links (H2).
const LINK_J = [S(), N(0, ok(0)), sleepOf('s1', 2), N(2, ok()), S(),
  N(4, ok(2))];
const LINK_HEAD = [...first(), T.fi(2, 'first'), T.consume(3),
  ...jturn(3, 4, 5, 2)];
const linkHist = (entries, tail) => hist(CHAIN.program, [one({
  journalOut: J(...LINK_J, ...entries), trace: [...LINK_HEAD, ...tail] },
'suspended')]);
const LINK_DELIVERS = linkHist([sleepOf('s1', 1)],
  [T.li(6, 2), T.deliver('s1', ok(), 3)]);
const LINK_ELSEWHERE = edit(CHAIN, (h) => {
  const t = h.attempts[0].trace;
  [t[9], t[10]] = [t[10], t[9]];
});
const LINK_TOO_LONG = edit(CHAIN, (h) => {
  h.attempts[0].journalOut[6].cmd.ms = 2;
});
const LINK_UNSPLIT = hist(CHAIN.program, [one({
  journalOut: J(S(), N(0, ok(0)), sleepOf('s1', 3), N(2, ok()), S(),
    N(4, ok(3)), O('success')),
  trace: [...first(), T.fi(2, 'first'), T.consume(3), ...jturn(3, 4, 5, 3),
    T.deliver('s1', ok(), 3), T.clock(3), T.exit('success'), LOCAL()] })],
'success');
const LINK_MISSING = linkHist([], []);
const LINK_TWICE = linkHist([sleepOf('s1', 1), sleepOf('s1', 1)],
  [T.li(6, 2), T.li(7, 2)]);

// ------------------------------------------ field and placement controls

// A required field left out, on each event type that carries one.
const withoutField = (pick, key) => edit(K4_TIMEOUT_FIRST, (h) => {
  delete h.attempts[1].trace.find(pick)[key];
});
const NO_ISSUE_CAUSE = withoutField((e) => e.t === 'issue'
  && e.cmdIdx === 3, 'cause');
const NO_DELIVER_TURN = withoutField((e) => e.t === 'deliver', 'turn');
const NO_INTERRUPT_TURN = withoutField((e) => e.t === 'interrupt'
  && e.cause === 'race', 'turn');
const NO_RELEASE_TURN = withoutField((e) => e.t === 'release'
  && e.op === 'c1', 'turn');
// A sample applied whose command the first journal turn issued, in the
// second journal turn, which crashes before its own sample.
const SAMPLE_OF_OTHER_TURN = hist(TWO_RUNS.program, [one({
  journalOut: J(S(), N(0, ok(0)), C('run', 'r1'), C('run', 'r2'),
    N(2, ok('a')), N(3, ok('b')), S(), N(6, ok(1)), S(), N(8, ok(2))),
  trace: [...first(), T.fi(2, 'first'), T.fi(3, 'first'), T.consume(4),
    T.turn('journal', 4), T.si(6, 4), T.consume(5), T.consume(7),
    T.sample(6, 1), T.deliver('r1', ok('a'), 4), T.turn('journal', 5),
    T.si(8, 5), T.consume(9), T.sample(6, 2)],
  effects: [eff('r1', 'ok'), eff('r2', 'ok')] }, 'crashed')]);
// Two closing local turns.
const TWO_LOCAL_TURNS = edit(CLOSING, (h) => {
  h.attempts[0].trace.push(LOCAL());
  h.attempts[0].end.at += 1;
});
// An operation released before its first issue (H7); the release also
// breaks H4's holder and exit rules (ruling 18).
const USED_BEFORE_ISSUE = hist(DAEMON_SLEEP, [one({
  journalOut: J(S(), N(0, ok(0)), sleepOf('s1'), O('success')),
  trace: [...first(), T.release('s1', 'exit', 'first', 'f1'),
    T.fi(2, 'first', 'f1'), T.exit('success'), LOCAL(),
    T.interrupt('f1', 'closing', 'local'),
    T.release('s1', 'interrupt', 'local', 'f1')] })], 'success');
// A delivery to the right holder with the wrong value, or the wrong op; the
// attempt crashes right after.
const wrongDelivery = (d) => hist(TWO_RUNS.program, [one({
  journalOut: J(S(), N(0, ok(0)), C('run', 'r1'), C('run', 'r2'),
    N(2, ok('a')), N(3, ok('b')), S(), N(6, ok(1))),
  trace: [...first(), T.fi(2, 'first'), T.fi(3, 'first'), T.consume(4),
    T.turn('journal', 4), T.si(6, 4), T.consume(5), T.consume(7),
    T.sample(6, 1), d],
  effects: [eff('r1', 'ok'), eff('r2', 'ok')] }, 'crashed')]);
const DELIVER_WRONG_VALUE = wrongDelivery(T.deliver('r1', ok('b'), 4));
const DELIVER_WRONG_OP = wrongDelivery(T.deliver('r2', ok('a'), 4));
// Output with the root still holding a run it never awaited or released.
const OUTPUT_STILL_HELD = hist(EXIT_RUN.program, [one({
  journalOut: J(S(), N(0, ok(0)), C('run', 'r1'), O('success')),
  trace: [...first(), T.fi(2, 'first'), T.exit('success'), LOCAL()] })],
'success');
// The pre-de-20 CLOSING: closing interrupts a non-daemon after `rootExit`.
const CLOSING_NON_DAEMON = edit(CLOSING, (h) => {
  h.program.fibers[1].daemon = false;
});

// ------------------------------- review mxm8hhtg-o1o67i (F1 to F8)

// F1 (overruled, R20): CALL409 with a violation in place of its delivery.
// The latch in the turn's work excuses the delivery; closing's local turn
// interrupts f0, which releases c1 (completed, so no cancel is owed).
const CALL409_LATCHED = hist(CALL409.program, [one({
  journalOut: J(S(), N(0, ok(0)), callOf('c1'), N(2, { invocationId: 'k1' }),
    N(2, { terminal: '409' }), S(), N(5, ok(1)), O('defect')),
  trace: [...first(), T.fi(2, 'first'), T.consume(3), T.consume(4),
    ...jturn(4, 5, 6, 1), T.violation('other'), LOCAL(),
    T.interrupt('f0', 'closing', 'local'),
    T.release('c1', 'interrupt', 'local')] })], 'defect', [callChild(2)]);

// F2, must fail S15: the id of c1 owes its cancel as the next event but
// `done`s; a warning comes first, and the cancel after it (EXIT_CALL), or
// none before a crash. Then a release's cancel issued after its turn's work
// has closed (C2's history with the cancel after closing's turn event).
const EXIT_CALL_WARN = insertAt(EXIT_CALL, 8, [T.warn(2, [], 0)], 0);
const EXIT_CALL_WARN_CRASH = hist(EXIT_CALL.program, [one({
  journalOut: J(S(), N(0, ok(0)), callOf('c1'), N(2, { invocationId: 'k1' })),
  trace: [...first(), T.fi(2, 'first'), T.release('c1', 'exit', 'first'),
    T.exit('success'), T.consume(3), T.warn(2, [], 0)] }, 'crashed')],
null, [callChild(2)]);
const CANCEL_AFTER_WINDOW = hist(C2_PROGRAM, [one({
  journalOut: J(...C2_E, sleepOf('s1', 0), N(11, ok()), S(), N(13, ok(1)),
    CC(3, 'executor'), O('cancelled')),
  trace: [...C2_HEAD, T.fi(11, 8), T.consume(12), ...jturn(12, 13, 14, 1),
    T.deliver('s1', ok(), 12), T.release('c2', 'exit', 12),
    T.exit('cancelled'), LOCAL(), T.ri(15, 12)] })], 'cancelled',
[callChild(2), callChild(3, { cancelled: true })]);

// F3 (R21): EXIT_BEFORE_K1 with an overflow at K1's sample latching
// closing. f1 already has its exit interrupt, so closing does not
// interrupt it again, though it still holds c1 in its region.
const exitK1Overflow = (tail) => hist(N2_PROGRAM, [one({
  journalOut: J(S(), N(0, ok(0)), callOf('c1'), X(), S(), N(4, ok(0))),
  trace: [...first(), T.fi(2, 'first', 'f1'),
    T.interrupt('f1', 'exit', 'first'), T.consume(3), ...jturn(3, 4, 5, 0),
    T.violation('overflow'), LOCAL(), ...tail] }, 'suspended')], null,
[callChild(2)]);
const EXIT_K1_OVERFLOW = exitK1Overflow([]);
const EXIT_K1_OVERFLOW_CLOSES_F1 = exitK1Overflow(
  [T.interrupt('f1', 'closing', 'local')]);

// F4, must fail H6: CALL409 with the consumed entry and the delivered value
// changed together, while the journal keeps its 409.
const FORGED_ENTRY = edit(CALL409, (h) => {
  const t = h.attempts[0].trace;
  t[6] = { ...T.consume(4),
    entry: { e: 'notif', idx: 4, of: 2, value: { terminal: 'x' } } };
  t[11] = T.deliver('c1', { terminal: 'x' }, 4);
});

// F5, must fail H4: an exit release right before a crashed cut, and the
// operation's first issue right after it. Within the cut nothing holds r1.
// (A run, not a sleep: S8.P8 would read the unjournaled issue as a
// released sleep continued, which its predicate, reading the journal,
// does not see.)
const POST_CUT_ISSUE = hist(EXIT_RUN.program, [att({
  journalOut: J(S(), N(0, ok(0))),
  trace: [...first(), T.release('r1', 'exit', 'first'),
    { ...T.fi(2, 'first'), cmd: { c: 'run', op: 'r1' } }],
  end: { kind: 'crashed', at: 4 } })]);

// R1 (mxmbg5gi), must pass H: CALL409 cut (ended) right after the id's
// consume. The 409's consume, its turn and its delivery all come after the
// cut, and the 409 never reached journalOut. H judges nothing after the
// cut; S7 and S12 read past it, so this is an H acceptance case only.
// The events after the cut carry the commands and entries they read, as
// the model records them, though none reached journalOut.
const POST_CUT_DELIVERY = edit(CALL409, (h) => {
  const a = h.attempts[0];
  const j = a.journalOut;
  a.trace[6] = { ...a.trace[6], entry: j[4] };
  a.trace[8] = { ...a.trace[8], cmd: j[5].cmd };
  a.trace[9] = { ...a.trace[9], entry: j[6] };
  a.journalOut = a.journalOut.slice(0, 4);
  a.end = { kind: 'ended', at: 5 };
  h.outcome = null;
});

// F6, must fail S13: a freeze in K1's work, then the root's interrupt.
const FROZEN_K1_T = [...A_HEAD.slice(0, 11), T.freeze(),
  T.interrupt('f0', 'cancel', 1)];
const FREEZE_THEN_CANCEL = afterEnded(P30363('ok'), A_E.slice(0, 7),
  FROZEN_K1_T, { end: endAt('retry', FROZEN_K1_T), ...A_CHILD });

// F7, must fail H6 (M1): PENDING_SAMPLE_END with s1 released before its
// result is consumed: the result gets no turn.
const RELEASED_THEN_TURN = insertAt(PENDING_SAMPLE_END, 5,
  [T.release('s1', 'exit', 'first')], 0);

// F8, must fail H1: CLOSING suspended right after `rootExit`, with no
// closing turn; a suspended end is not a stop.
const CLOSING_SUSPENDED = hist(CLOSING_PROGRAM(true), [one({
  journalOut: J(S(), N(0, ok(0)), callOf('c1')),
  trace: [...first(), T.fi(2, 'first', 'f1'), T.exit('success')] },
'suspended')], null, [callChild(2)]);

// ------------------------------- review mxmc49hd-1ndqi1 (F1 to F9)

// F1, must fail H: CALL409 with the 409's consume carrying a forged cancel
// entry, a root cancel interrupt in place of the delivery, and a crash.
// journalOut keeps the 409 at index 4, so the turn is the 409's and there
// is no K1: H1 rejects the consume, and H5 the interrupt.
const FORGED_CANCEL = hist(CALL409.program, [one({
  journalOut: J(S(), N(0, ok(0)), callOf('c1'), N(2, { invocationId: 'k1' }),
    N(2, { terminal: '409' }), S(), N(5, ok(1))),
  trace: [...first(), T.fi(2, 'first'), T.consume(3),
    { ...T.consume(4), entry: { e: 'cancel', idx: 4 } },
    ...jturn(4, 5, 6, 1), T.interrupt('f0', 'cancel', 4)] }, 'crashed')],
null, [callChild(2)]);
// F1's single-rule control: only the id's consumed value differs from the
// journal, which nothing else reads.
const FORGED_ID_VALUE = edit(CALL409, (h) => {
  h.attempts[0].trace[5] = { ...T.consume(3),
    entry: { e: 'notif', idx: 3, of: 2, value: { invocationId: 'zz' } } };
});

// F2, must fail H3: S13_30363 with send 4's first id (entry 9) left
// unconsumed, a second id (10) consumed, and the attach naming it. Only the
// journal's first id notification owes anything.
const DUP_E = [...A_E.slice(0, 10), N(4, { invocationId: 'k4b' })];
const DUP_ID_ATTACH = variantA([...DUP_E, attachOf('c1', 'inv:1')],
  [T.consume(10), T.ii(11, 10, 'f0')]);
// H accepts the second id alone (it owes nothing), and the first id
// consumed after it, owing the attach (S12 rejects both orders).
const DUP_ID_ONLY = variantA(DUP_E, [T.consume(10)]);
const DUP_ID_THEN_FIRST = variantA([...DUP_E, attachOf('c1', 'inv:1')],
  [T.consume(10), T.consume(9), T.ii(11, 9, 'f0')]);

// F3, must pass H: GENUINE_MISMATCH with the deadline sleep issued after
// the cut. The mismatch is judged on the last issue within the cut.
const MISMATCH_TAIL = edit(GENUINE_MISMATCH, (h) => {
  h.attempts[0].trace.push({ ...T.di(3, 2),
    cmd: { c: 'sleep', op: 'deadline', ms: 1 } });
});

// F4, must pass S14(d) and H: CUT_AFTER_OWN_SAMPLE with the consume that
// moves CUT_PAST_OWN_SAMPLE past R's work, after the cut. The attempt
// still stopped in R's work (ruling 16).
const CUT_AFTER_OWN_SAMPLE_TAIL = edit(CUT_AFTER_OWN_SAMPLE, (h) => {
  h.attempts[1].trace.push({ ...T.consume(13),
    entry: { e: 'notif', idx: 13, of: 4, value: { invocationId: 'k4' } } });
});

// F5: SLEEPS with s1 named `constructor`, a name an object inherits.
const renameOp = (h, from, to) => JSON.parse(JSON.stringify(h)
  .replaceAll(`"${from}"`, `"${to}"`));
const SLEEPS_CONSTRUCTOR = renameOp(SLEEPS, 's1', 'constructor');

// F7 (ruling 11): DAEMON_COMP_AT_CLOSING with no result consumed. f1's
// compensation is unfinished when closing interrupts f1, which releases
// it; a compensation owes no executor cancel.
const DAEMON_COMP_UNFINISHED = daemonCompHist(true,
  [N(7, ok()), S(), N(15, ok(1))],
  [T.consume(14), T.turn('journal', 14), T.si(15, 14), T.consume(16),
    T.sample(15, 1), T.deliver('s3', ok(), 14)]);

// ------------------------------- review mxmdzhik-nccv3m (F1 to F4)

// F1: EXIT_CALL with a second id of c1 in the journal, and only that one
// consumed. The journal's first id (3) records the call; it is never
// consumed, so nothing is owed and the attempt may suspend with no cancel.
// A cancel issued on the second id is one nothing owes (H3, S15).
const SECOND_ID_E = [S(), N(0, ok(0)), callOf('c1'),
  N(2, { invocationId: 'k1' }), N(2, { invocationId: 'k1b' })];
const SECOND_ID_T = [...first(), T.fi(2, 'first'),
  T.release('c1', 'exit', 'first'), T.exit('success'), T.consume(4)];
const SECOND_ID_ONLY = hist(EXIT_CALL.program, [one({
  journalOut: J(...SECOND_ID_E), trace: [...SECOND_ID_T, LOCAL()] },
'suspended')], null, [callChild(2)]);
const SECOND_ID_CANCEL = hist(EXIT_CALL.program, [one({
  journalOut: J(...SECOND_ID_E, CC(2, 'executor')),
  trace: [...SECOND_ID_T, T.ii(5, 4), LOCAL()] }, 'suspended')], null,
[callChild(2, { cancelled: true })]);

// H0 (R30): histories that do not decode against HISTORY.md's format.
// F2: EXIT_CALL's exit release, and an interrupt in CALL409's delivery
// turn, with causes the format does not list.
const RELEASE_CAUSE_UNKNOWN = edit(EXIT_CALL, (h) => {
  h.attempts[0].trace[5].cause = 'unlisted';
});
const INTERRUPT_CAUSE_UNKNOWN = insertAt(CALL409, 12,
  [T.interrupt('f0', 'unlisted', 4)], 0);
// F3: SLEEPS with s1 named `__proto__`, which an object's own-property
// table cannot hold as a plain assignment.
const SLEEPS_PROTO = renameOp(SLEEPS, 's1', '__proto__');
// F4: CALL409_LATCHED, whose program declares only f0, with closing also
// interrupting f1.
const CLOSING_UNDECLARED = insertAt(CALL409_LATCHED, 15,
  [T.interrupt('f1', 'closing', 'local')], 0);
// Controls for the other fields H0 reads: an issue cause kind, an event
// type and an end kind the format does not list.
const ISSUE_CAUSE_UNKNOWN = edit(EXIT_CALL, (h) => {
  h.attempts[0].trace[8].cause = { by: 'unlisted', entryIdx: 3 };
});
const EVENT_TYPE_UNKNOWN = insertAt(CALL409, 12, [{ t: 'unlisted' }], 0);
const END_KIND_UNKNOWN = edit(CALL409, (h) => {
  h.attempts[0].end.kind = 'unlisted';
});

// ------------------------------- de-21: gate review mxmez3pn-u0kuph

// F1: TWO_RACES with a violation of a kind the format does not list, and
// with a race statement's required `ops` deleted. H0 decodes the history
// before any rule reads a field, so neither is judged by a later rule.
const KIND_UNLISTED = insertAt(TWO_RACES, 24, [T.violation('impossible')],
  0);
const RACE_NO_OPS = edit(TWO_RACES, (h) => {
  delete h.program.fibers[0].body[4].ops;
});

// F2: a root with no region holds b and d at K1, a and c having been
// delivered while it awaits e. K1 interrupts it at `await e`: it releases
// e (interrupt), and must release b and d with cause interrupt or exit in
// the same turn's work (H4). The negative releases b with cause race. The
// companions: the right releases, and a kill in K1's work before them,
// which excuses them (Terms, "Obligations inside a turn").
const F2_PROGRAM = prog([{ s: 'sleep', op: 'a', ms: 0 },
  { s: 'sleep', op: 'b', ms: 3 }, { s: 'sleep', op: 'c', ms: 0 },
  { s: 'sleep', op: 'd', ms: 3 }, { s: 'sleep', op: 'e', ms: 1 },
  { s: 'await', op: 'e' }, { s: 'race', ops: ['a', 'b'] },
  { s: 'race', ops: ['c', 'd'] }, ret]);
const F2_E = [S(), N(0, ok(0)), sleepOf('a', 0), sleepOf('b', 2),
  sleepOf('c', 0), sleepOf('d', 2), sleepOf('e'), N(2, ok()), S(),
  N(8, ok(0)), N(4, ok()), S(), N(11, ok(0)), X(), S(), N(14, ok(0))];
const F2_HEAD = [...first(), T.fi(2, 'first'), T.fi(3, 'first'),
  T.fi(4, 'first'), T.fi(5, 'first'), T.fi(6, 'first'), T.consume(7),
  ...jturn(7, 8, 9, 0), T.deliver('a', ok(), 7), T.consume(10),
  ...jturn(10, 11, 12, 0), T.deliver('c', ok(), 10), T.consume(13),
  ...jturn(13, 14, 15, 0), T.interrupt('f0', 'cancel', 13),
  T.release('e', 'interrupt', 13)];
const f2Output = (releases) => hist(F2_PROGRAM, [one({
  journalOut: J(...F2_E, O('cancelled')),
  trace: [...F2_HEAD, ...releases, T.exit('cancelled'), LOCAL()] })],
'cancelled');
const RACE_AFTER_CANCEL = f2Output([T.interrupt('f0', 'race', 13),
  T.release('b', 'race', 13), T.release('d', 'exit', 13)]);
const EXIT_AFTER_CANCEL = f2Output([T.release('b', 'exit', 13),
  T.release('d', 'exit', 13)]);
const KILLED_IN_K1 = hist(F2_PROGRAM, [one({ journalOut: J(...F2_E),
  trace: F2_HEAD }, 'killed')]);

// F3: TWO_RACES with the interrupt paired with b's release moved before
// a's delivery. c's earlier delivery won the other race, and a's
// delivery comes before b's release, but the release pairs with an
// interrupt at which no race naming b had been won (H5).
const swapAt = (k) => (t) => t.splice(k, 2, t[k + 1], t[k]);
const INTERRUPT_BEFORE_WINNER = edit(TWO_RACES, (h) => {
  const t = h.attempts[0].trace;
  swapAt(t.findIndex((e) => e.t === 'deliver' && e.op === 'a'))(t);
});

// F4: S13_30363 with the id entry 9, which owed and got the attach,
// consumed a second time with its genuine content. It owes nothing new.
const CONSUMED_AGAIN = variantA(A_E, [...A_TAIL, T.consume(9)]);

// ------------------------------- de-21: review mxuuxod1-uk8nkt

// F2: ISSUE55_B-S15 with attempt 1's consume of entry 9, c1's genuine
// first id, moved to the front of the trace, before c1 is issued. The
// consume still records the id (Terms, "Recorded"), so c1's exit release
// owes the executor's cancel, which the attempt issues. H accepts it.
const ID_BEFORE_CALL = edit(ISSUE55['ISSUE55_B-S15'], (h) => {
  const t = h.attempts[1].trace;
  t.unshift(...t.splice(24, 1));
});

// F4: CALL409 with attempt 0's journalIn deleted, its end deleted, or null
// inserted as its second trace event. The H monitor decodes each stream
// item before the frame reads it, so each fails H0, as in the predicate.
const NO_JOURNAL_IN = edit(CALL409, (h) => { delete h.attempts[0].journalIn; });
const NO_END = edit(CALL409, (h) => { delete h.attempts[0].end; });
const NULL_EVENT = edit(CALL409, (h) => {
  h.attempts[0].trace.splice(1, 0, null);
});

// HISTORY.md, "Journal entries": entries are numbered in journal order, so
// entry k has idx k; EXIT_CALL's Output entry numbered 1. A consume carries
// the entry it names ("Trace events"); EXIT_CALL's consume of entry 3
// carrying an entry numbered 2.
const JOURNAL_MISNUMBERED = edit(EXIT_CALL, (h) => {
  h.attempts[0].journalOut[5].idx = 1;
});
// "OpName ... unique per program text (see H0)": CUT_BEFORE_SAMPLE with its
// finalizer's call named as the sleep of its body.
const DUPLICATE_OP = edit(CUT_BEFORE_SAMPLE, (h) => {
  h.program.fibers[0].body[0].finalizer[0].op = 's1';
});
const CONSUME_IDX_DIFFERS = edit(EXIT_CALL, (h) => {
  h.attempts[0].trace[7].entry = { e: 'notif', idx: 2, of: 2,
    value: { invocationId: 'k1' } };
});

// F5: KILLED with a freeze carrying a `pos` field appended to its last
// attempt's trace. The format lists no `pos` on an event, so H0 rejects
// it; the frame's own position must not hide it from the decode.
const lastTrace = (h) => h.attempts.at(-1).trace;
const POS_ON_EVENT = edit(KILLED, (h) => {
  lastTrace(h).push({ t: 'freeze', pos: 99 });
});
const posPath = `attempts.${KILLED.attempts.length - 1}.trace.${
  lastTrace(KILLED).length}.pos`;

// F6: CALL409 with its `attempts` deleted. H0 reports the missing field,
// and the predicate reads nothing of it first. A stream cannot carry a
// history without attempts, so only the predicate is tested on it.
const NO_ATTEMPTS = edit(CALL409, (h) => { delete h.attempts; });

// Known gaps (de-20). P8: RACE_SLEEP cut (crashed) at s1's race release,
// then an issue of s1's next link that never reached the journal.
const POST_CUT_LINK = edit(RACE_SLEEP, (h) => {
  const a = h.attempts[0];
  a.journalOut = a.journalOut.slice(0, 7);
  a.trace = [...a.trace.slice(0, 14),
    { ...T.li(7, 3), cmd: { c: 'sleep', op: 's1', ms: 2 } }];
  a.end = { kind: 'crashed', at: 13 };
  h.outcome = null;
});

// S6: a blocked violation after the race consumed c1's second id but not
// the journal's first, so c1's id is still pending (Terms, "Recorded").
const BLOCKED_SECOND_ID = hist(EXIT_CALL.program, [one({
  journalOut: J(...SECOND_ID_E),
  trace: [...first(), T.fi(2, 'first'), T.consume(4),
    T.violation('blocked')] }, 'suspended')], null, [callChild(2)]);

// S23: CLOSING with a second id of c1 in the journal, and only that one
// consumed before Output: the journal's first id was never consumed.
const CLOSING_SECOND_ID = hist(CLOSING_PROGRAM(true), [one({
  journalOut: J(S(), N(0, ok(0)), callOf('c1'), N(2, { invocationId: 'k1' }),
    N(2, { invocationId: 'k1b' }), CC(2, 'executor'), O('success')),
  trace: [...first(), T.fi(2, 'first', 'f1'), T.exit('success'), LOCAL(),
    T.interrupt('f1', 'closing', 'local'),
    T.release('c1', 'interrupt', 'local', 'f1'), T.consume(4),
    T.ii(5, 4)] })], 'success', CLOSING_CHILD);

// ------------------------------- de-21: review mxuzcp70-rd6nzt

// F1: histories with several faults at once. H0 names the first in the
// stream's order (the program, each attempt, then the rest of the root),
// and H reads no field of a part that has not decoded. Each is judged by
// the predicate alone: a stream cannot carry a history without attempts,
// or a field on its root.
const MANY_FAULTS = [
  ['NO_ATTEMPTS_ROOT_EXTRA', edit(EXIT_CALL, (h) => {
    delete h.attempts;
    h.extra = true;
  }), 'attempts'],
  ['ATTEMPTS_NOT_ARRAY', edit(EXIT_CALL, (h) => {
    h.attempts = { length: 1 };
    h.extra = true;
  }), 'attempts'],
  ['NULL_EVENT_ROOT_EXTRA', edit(EXIT_CALL, (h) => {
    h.attempts[0].trace[1] = null;
    h.extra = true;
  }), 'attempts.0.trace.1'],
  ['ROOT_EXTRA', edit(EXIT_CALL, (h) => { h.extra = true; }), 'extra'],
  ['NULL_HISTORY', null, 'its root'],
];

// The review's mutants, built as agreement.test.mjs builds them, end.at
// unchanged. A move (F3, F4) takes event `from` of attempt 0 out and puts
// it back at `to` of what is left.
const moved = (h, from, to) => edit(h, (c) => {
  const t = c.attempts[0].trace;
  t.splice(to, 0, ...t.splice(from, 1));
});
// F5: EXIT_CALL with an exit release of an operation the program does not
// declare, inserted at trace index 4. It decodes (an OpName need not be
// declared), so every statement must give it a verdict without throwing
// (task ruling 4, R6).
const UNDECLARED_RELEASE = edit(EXIT_CALL, (c) => {
  c.attempts[0].trace.splice(4, 0, { t: 'release', fiber: 'f0',
    op: 'undeclared', cause: 'exit', turn: 'first' });
});
// [name, history, check, the predicate's message or null for accept]
const REVIEW_5 = [
  ['DEADLINE_RESULT_FIRST', moved(DEADLINE, 8, 0), 'S4',
    "race consumed a deadline completion after its run's result"],
  ['EXIT_CALL_CANCEL_LATE', moved(EXIT_CALL, 4, 8), 'S15', null],
  ['CLOSING_RELEASES_LATE', moved(CLOSING_RELEASES, 4, 12), 'S15', null],
  ['UNDECLARED_RELEASE', UNDECLARED_RELEASE, null, null],
  // The rename mutation's first find: the sample's enter renamed. The
  // enter still names the sample's command, so the sample passed the gate.
  ['SAMPLE_ENTER_RENAMED', edit(SAMPLE_KILLED_OK, (c) => {
    c.attempts[0].trace[3].op = 'undeclared';
  }), 'S20', null],
];

// ----------------------------------- ruling 2: the first draft's wording

// Must-pass histories of Appendix A's tables that a first draft rejected,
// each with that draft's wording rebuilt in a few lines from the row's
// note (the draft itself is not in the brief). A draft takes the history
// and one attempt, and returns true when it rejects the attempt.
const evs = (a) => a.trace.slice(0, a.end.at + 1)
  .map((e, pos) => ({ ...e, pos }));
const entryIn = (a, idx) => a.journalOut.find((e) => e.idx === idx);
const issuedIn = (a) => evs(a).filter((e) => e.t === 'issue')
  .map((e) => ({ ...e, cmd: e.cmd ?? entryIn(a, e.cmdIdx)?.cmd }));
const isIdEntry = (n) => n?.e === 'notif' && 'invocationId' in (n.value ?? {});
const stmtsOf = (h) => h.program.fibers.flatMap((f) => f.body);
const opOfEntry = (a, idx) => entryIn(a, entryIn(a, idx)?.of)?.cmd?.op;
// The events after `pos` up to the next event of a type in `ends`.
const upTo = (a, pos, ends) => {
  const rest = evs(a).filter((e) => e.pos > pos);
  const n = rest.findIndex((e) => ends.includes(e.t));
  return n < 0 ? rest : rest.slice(0, n);
};
// The operations `fiber` started before `pos` and still holds.
const heldAt = (a, fiber, pos) => issuedIn(a).filter((e) => e.pos < pos
  && e.fiber === fiber && e.cause?.by === 'fiber').map((e) => e.cmd?.op)
  .filter((op) => !evs(a).some((x) => x.pos < pos && x.op === op
    && (x.t === 'deliver' || x.t === 'release')));
const WORK_ENDS = ['consume', 'turn'];

// finding 1: a deadline sleep is an operation, held until it is released.
const deadlineHeld = (h, a) => a.end.kind === 'output' && issuedIn(a)
  .some((e) => e.cmd?.op === 'deadline')
  && !evs(a).some((x) => x.t === 'release' && x.op === 'deadline');
// 3f0cf20: a run statement that declares a deadline always has its sleep.
const deadlineAlways = (h, a) => stmtsOf(h).some((st) => st.deadline)
  && !issuedIn(a).some((e) => e.cmd?.op === 'deadline');
// N4: a run with a deadline is always followed by its sleep.
const deadlineAfterRun = (h, a) => issuedIn(a).some((e, k, all) =>
  stmtsOf(h).some((st) => st.op === e.cmd?.op && st.deadline)
  && all[k + 1]?.cmd?.op !== 'deadline');
// finding 2, N1: an interrupted fiber (or one that lost a race) releases
// everything it holds in the same turn's work, regions or not.
const keepsPast = (causes) => (h, a) => evs(a).some((x) =>
  x.t === 'interrupt' && causes.includes(x.cause)
  && heldAt(a, x.fiber, x.pos).some((op) => !upTo(a, x.pos, WORK_ENDS)
    .some((y) => y.t === 'release' && y.op === op)));
// findings 12, N2, second look: K1 always interrupts the root.
const cancelAlways = (h, a) => evs(a).some((e) => e.t === 'turn'
  && entryIn(a, e.entryIdx)?.e === 'cancel')
  && !evs(a).some((e) => e.t === 'interrupt' && e.cause === 'cancel');
// finding 16: every sample a turn issues is applied.
const sampleAlways = (h, a) => issuedIn(a).some((e) => e.cause?.by
  === 'sample' && !evs(a).some((x) => x.t === 'sample'
  && x.cmdIdx === e.cmdIdx));
// findings 3, 17, second look, F1: a journal turn for a result whose
// sample is applied always delivers it.
const turnDelivers = (h, a) => evs(a).filter((t) => t.t === 'turn'
  && t.cause === 'journal').some((t) => {
  const n = entryIn(a, t.entryIdx);
  const seg = upTo(a, t.pos, ['turn']);
  return n?.e === 'notif' && !isIdEntry(n) && seg.some((e) => e.t === 'sample')
    && !seg.some((e) => e.t === 'deliver');
});
// N5: a compensation's result consumed before a suspended end has a turn.
const isAttachResult = (a, idx) => !isIdEntry(entryIn(a, idx))
  && entryIn(a, entryIn(a, idx)?.of)?.cmd?.c === 'attach';
const resultTurnless = (h, a) => a.end.kind === 'suspended'
  && evs(a).some((c) => c.t === 'consume' && isAttachResult(a, c.entryIdx)
    && !evs(a).some((t) => t.t === 'turn' && t.entryIdx === c.entryIdx));
// finding 4: a compensation's result is delivered, or released before the
// root's exit.
const lostAtExit = (h, a) => {
  const exit = evs(a).find((e) => e.t === 'rootExit')?.pos ?? Infinity;
  return evs(a).some((c) => c.t === 'consume'
    && isAttachResult(a, c.entryIdx) && !evs(a).some((x) =>
      (x.t === 'deliver' && x.turn === c.entryIdx) || (x.t === 'release'
        && x.op === opOfEntry(a, c.entryIdx) && x.pos < exit)));
};
// 3f0cf20: a refused start's defect is delivered.
const refusalUndelivered = (h, a) => evs(a).some((v) =>
  v.kind === 'refusedAtClosing'
  && !evs(a).some((d) => d.t === 'deliver' && d.pos > v.pos));
// C4: a race's winner is delivered in the turn that settles it.
const winnerElsewhere = (h, a) => evs(a).some((r) => r.t === 'release'
  && r.cause === 'race' && !evs(a).some((d) => d.t === 'deliver'
    && d.turn === r.turn && stmtsOf(h).some((st) => st.s === 'race'
      && st.ops.includes(d.op) && st.ops.includes(r.op))));
// D2: one race interrupt per fiber per turn.
const twoRaceInterrupts = (h, a) => evs(a).some((x) => x.t === 'interrupt'
  && x.cause === 'race' && evs(a).some((y) => y.pos > x.pos
    && y.t === 'interrupt' && y.cause === 'race' && y.fiber === x.fiber
    && y.turn === x.turn));
// N4: a release of a call whose id was consumed first is always followed
// by its cancel, a freeze or not.
const idBefore = (a, r) => evs(a).some((c) => c.t === 'consume'
  && c.pos < r.pos && isIdEntry(entryIn(a, c.entryIdx))
  && opOfEntry(a, c.entryIdx) === r.op);
const releaseUncancelled = (h, a) => evs(a).some((r) => r.t === 'release'
  && idBefore(a, r) && !issuedIn(a).some((x) => x.pos > r.pos
    && x.cmd?.c === 'cancelCall'));
// 3f0cf20: closing interrupts only daemons.
const closingNonDaemon = (h, a) => evs(a).some((x) => x.t === 'interrupt'
  && x.cause === 'closing'
  && !h.program.fibers.find((f) => f.id === x.fiber)?.daemon);
// finding 10: interrupts lie only in a first or journal turn's work.
const localInterrupt = (h, a) => evs(a).some((x) => x.t === 'interrupt'
  && evs(a).filter((t) => t.t === 'turn' && t.pos < x.pos).at(-1)?.cause
    === 'local');
// N3, C2: an interrupted fiber releases everything with cause interrupt.
const exitAfterInterrupt = (h, a) => evs(a).some((r) => r.t === 'release'
  && r.cause === 'exit' && evs(a).some((x) => x.t === 'interrupt'
    && x.cause !== 'race' && x.fiber === r.fiber && x.pos < r.pos));

// [the draft's wording, its check, the must-pass histories it rejects]
const DRAFTS_H = [
  ['a deadline sleep is held until released', deadlineHeld,
    ['RUN_DEADLINE_OUTPUT']],
  ['a deadline run always has its sleep', deadlineAlways,
    ['DEADLINE_REFUSED']],
  ['a deadline run is always followed by its sleep', deadlineAfterRun,
    ['GENUINE_MISMATCH']],
  ['an interrupted fiber releases all it holds in the turn',
    keepsPast(['exit', 'cancel', 'closing']), ['REGION_AT_RETURN']],
  ['a race loss releases all the fiber holds', keepsPast(['race']),
    ['RACE_KEEPS_CALL']],
  ['K1 always interrupts the root', cancelAlways, ['CANCEL_THEN_CRASH',
    'CANCEL_THEN_FREEZE', 'K1_APPLIED_CRASH', 'EXIT_BEFORE_K1']],
  ['every sample a turn issues is applied', sampleAlways,
    ['PENDING_SAMPLE_END', 'R_WHILE_SAMPLE_PENDING']]];
const DRAFTS_S = [
  ['a result turn whose sample is applied delivers', turnDelivers,
    ['FREEZE_IN_R_WORK', 'CUT_AFTER_OWN_SAMPLE', 'CHAIN',
      'CALL409_LATCHED']],
  ['a compensation result consumed before suspending has a turn',
    resultTurnless, ['R_WHILE_SAMPLE_PENDING']],
  ['a compensation result is delivered or released before the exit',
    lostAtExit, ['DAEMON_COMP_AT_CLOSING']],
  ['a refused start delivers its defect', refusalUndelivered,
    ['REFUSED_AT_CLOSING', 'REFUSED_IN_LATCHING_TURN']],
  ['a race winner is delivered in the settling turn', winnerElsewhere,
    ['EARLIER_WINNER']],
  ['one race interrupt per fiber per turn', twoRaceInterrupts,
    ['TWO_RACES']],
  ['a release after a recorded id is always cancelled', releaseUncancelled,
    ['FREEZE_BEFORE_CANCEL']],
  ['closing interrupts only daemons', closingNonDaemon,
    ['VIOLATION_CLOSING']],
  ['interrupts lie only in first or journal turns', localInterrupt,
    ['DAEMON_AT_CLOSING']],
  ['an interrupted fiber releases only with cause interrupt',
    exitAfterInterrupt, ['CLOSING_RELEASES', 'REGION_FINALIZER']]];
const DRAFTS = [...DRAFTS_H, ...DRAFTS_S];

// ------------------------------------------------------ registration

// Must pass every predicate.
const H_VALID = { S13_30363, S13_30363_TERMINAL, S13_FINALIZER_SEND,
  S13_EXECUTOR_CANCEL, S13_ID_IN_PENDING, K4_TIMEOUT_FIRST, K4_ID_FIRST,
  K4_OUTCOME_FIRST, K4_NO_ID, CUT_KILLED, CUT_CRASHED, CUT_ENDED,
  CUT_AFTER_OWN_SAMPLE, DAEMON_COMP_AT_CLOSING, FREEZE_BEFORE_R_SAMPLE,
  FREEZE_IN_R_WORK, R_WHILE_SAMPLE_PENDING, RUN_DEADLINE_OUTPUT,
  DEADLINE_REFUSED, TWO_DEADLINES, REGION_AT_RETURN, DAEMON_AT_CLOSING,
  CANCEL_THEN_CRASH, CANCEL_THEN_FREEZE, K1_APPLIED_CRASH, PENDING_SAMPLE_END,
  REFUSED_AT_CLOSING, REFUSED_IN_LATCHING_TURN, RACE_KEEPS_CALL,
  EXIT_BEFORE_K1, CLOSING_RELEASES, REGION_FINALIZER, EARLIER_WINNER,
  TWO_RACES, FREEZE_BEFORE_CANCEL, FROZEN_ID_REPLAY, VIOLATION_CLOSING,
  CALL409_LATCHED, EXIT_K1_OVERFLOW, DAEMON_COMP_UNFINISHED };
Object.assign(VALID, H_VALID);

const ALL_IDS = predicates.map((p) => p.id);
// Must pass the predicates named (rulings 14 and 19).
const NAMED_PASS = [['GENUINE_MISMATCH', GENUINE_MISMATCH, ['H']],
  // de-21: S7 judges only the events within the cut, as H does.
  ['POST_CUT_DELIVERY', POST_CUT_DELIVERY, ['H', 'S7']],
  // de-21, F4, and F2's companions.
  ['CONSUMED_AGAIN', CONSUMED_AGAIN, ['H']],
  // Review mxuuxod1-uk8nkt F2: an id consumed before its call is issued.
  ['ID_BEFORE_CALL', ID_BEFORE_CALL, ['H']],
  ['EXIT_AFTER_CANCEL', EXIT_AFTER_CANCEL, ['H']],
  ['KILLED_IN_K1', KILLED_IN_K1, ['H']],
  // de-21: the unjournaled issue after the cut continues nothing.
  ['POST_CUT_LINK', POST_CUT_LINK, ['S8.P8']],
  ['LIVE_AFTER_K1', LIVE_AFTER_K1,
    ALL_IDS.filter((id) => !['S21', 'S23'].includes(id))],
  ['DUP_ID_ONLY', DUP_ID_ONLY, ['H']],
  ['DUP_ID_THEN_FIRST', DUP_ID_THEN_FIRST, ['H']],
  ['MISMATCH_TAIL', MISMATCH_TAIL, ['H']],
  // S4 rejects the race consuming entry 4 past entry 3, a member.
  ['SECOND_ID_ONLY', SECOND_ID_ONLY, ALL_IDS.filter((id) => id !== 'S4')],
  // S22 forbids any event after a kill, so it is left out.
  ['CUT_AFTER_OWN_SAMPLE_TAIL', CUT_AFTER_OWN_SAMPLE_TAIL,
    ALL_IDS.filter((id) => id !== 'S22')]];
// Known disagreements, each awaiting the owner's ruling on fibers blocked
// at closing: the predicate rejects a must-pass history with this message.
const KNOWN = [['LIVE_AFTER_K1', LIVE_AFTER_K1, 'S21',
  'output outcome breaks precedence'],
['LIVE_AFTER_K1', LIVE_AFTER_K1, 'S23',
  'exit after a cancellation reported the wrong outcome']];

// The messages the must-fail cases expect, by invariant and statement. H0
// names the path of the first field that fails to decode (de-21).
const H0 = (path) => `H0: history does not decode at ${path}`;
const H1 = {
  place: 'H1: event outside the work of the turn it names',
  handler: "H1: handler event outside every turn's work",
  cause: 'H1: journal turn caused by an entry that is no cause',
  latch: 'H1: turn taken after closing latched',
  local: "H1: local turn other than closing's one",
  noLocal: "H1: output without closing's local turn",
  unclosed: 'H1: closing latched without its local turn',
  mismatch: 'H1: end marked mismatch matches the journal',
  foreign: 'H1: a violation of kind foreign',
  owner: 'H1: sample applied for a turn that did not issue it',
  deadline: 'H1: deadline sleep is not the next issue after its run',
  link: "H1: next link outside the turn of the previous link's completion",
  field: 'H1: event has no turn field',
  consume: 'H1: consumed entry differs from the journal',
};
const H2 = {
  field: 'H2: issue has no cause',
  by: 'H2: cause does not fit the command',
  stmt: 'H2: command matches no statement of its fiber',
  link: 'H2: link does not continue its sleep',
  linkTwice: 'H2: two next links for one completion',
  linkMissing: 'H2: next link not issued',
  deadlineMissing: 'H2: run issued without its deadline sleep',
};
const H3 = {
  missing: 'H3: owed command not issued',
  unowed: 'H3: command issued that nothing owes',
  sendResult: 'H3: result notification of a send',
  output: 'H3: output with a released call not cancelled',
};
const H4 = {
  holder: 'H4: release of an operation the fiber does not hold',
  race: "H4: race release without the race's winner",
  interrupt: 'H4: interrupt release the fiber could not make',
  exit: 'H4: event of a fiber after its exit release',
  sameTurn: 'H4: interrupted fiber kept an operation past the turn',
  output: 'H4: output with an operation still held',
};
const H5 = {
  cancel: "H5: cancel interrupt not of the root in K1's work",
  cancelAfterExit: 'H5: cancel interrupt after an exit interrupt',
  rootAfterExit: 'H5: root event after an exit interrupt',
  closing: 'H5: closing interrupt closing may not make',
  closingMissing: 'H5: fiber holding an operation not interrupted at closing',
  racePair: 'H5: race interrupts and releases do not pair',
  raceLoser: 'H5: race release names no loser of a race won before its'
    + ' interrupt',
  timeout: 'H5: timeout interrupt',
};
const H6 = {
  latched: 'H6: delivery or start after closing latched',
  entry: "H6: delivery does not match its turn's entry",
  link: 'H6: delivery of a sleep link before the last',
  holder: 'H6: delivery to a fiber that does not hold the operation',
  missing: 'H6: journal turn did not deliver its entry',
  refused: 'H6: refused start outside closing',
  dropped: 'H6: journal turn for a result its holder had released',
};
const H7 = 'H7: operation used before its first issue';
const S13_MSG = {
  later: LATER_MSG,
  notInterrupted: 'first cancel turn did not interrupt the root',
  afterExit: "cancellation interrupt after the root's body ended",
  stopped: 'cancellation interrupt after a stop in the first cancel turn',
};
const S15_MSG = "interrupted fiber's call not cancelled";

// The must-fail tables follow, in groups (R2 of mxmbg5gi), and MUST_FAIL
// joins them in this order.

// #61 (S13 parts 2 and 3).
const FAIL_61_S13 = [
  ['LATER_DELIVERS', LATER_DELIVERS, 'S13', LATER_MSG, ['part2', 'part3']],
  ['LATER_INTERRUPTS', LATER_INTERRUPTS, 'S13', LATER_MSG,
    ['part2', 'part3']],
  ['LATER_ISSUES', LATER_ISSUES, 'S13', LATER_MSG, ['part2', 'part3']],
  ['ID_THEN_DELIVERS', ID_THEN_DELIVERS, 'S13', LATER_MSG, ['part2']],
  ['ID_THEN_DELIVERS', ID_THEN_DELIVERS, 'H', H1.place,
    ['H1.place', 'H6.deliver']],
  ['ID_THEN_INTERRUPTS', ID_THEN_INTERRUPTS, 'S13', LATER_MSG, ['part2']],
  ['ID_THEN_INTERRUPTS', ID_THEN_INTERRUPTS, 'H', H1.place,
    ['H1.place', 'H5.timeout']],
  ['ID_THEN_HANDLER', ID_THEN_HANDLER, 'S13', LATER_MSG, ['part2']],
  ['CLOCK_IN_K2', CLOCK_IN_K2, 'S13', LATER_MSG, ['part3']],
  ['EXIT_IN_K2', EXIT_IN_K2, 'S13', LATER_MSG, ['part3']],
  ['CLOCK_BEFORE_SAMPLE', CLOCK_BEFORE_SAMPLE, 'H', H1.handler,
    ['H1.place']],
];

// #61 (H3, H2, H4). A wrong command where one is owed breaks H3 both ways
// (TWO_WAYS): nothing owes it, and the owed one is missing. SINGLE_RULE
// shows each direction rejecting it alone.
const TWO_WAYS = ['H3.extra', 'H3.id'];
const FAIL_61_H = [
  ['ID_THEN_OTHER_ATTACH', ID_THEN_OTHER_ATTACH, 'H', H3.unowed, TWO_WAYS],
  ['ID_THEN_WRONG_KEY', ID_THEN_WRONG_KEY, 'H', H3.unowed, TWO_WAYS],
  ['ATTACH_BY_OTHER', ATTACH_BY_OTHER, 'H', H3.unowed, TWO_WAYS],
  ['D10_NO_ATTACH', D10_NO_ATTACH, 'H', H3.missing, ['H3.id']],
  ['SECOND_ID', SECOND_ID, 'H', H3.unowed, ['H3.extra']],
  ['ID_THEN_OTHER_CANCEL', ID_THEN_OTHER_CANCEL, 'H', H3.unowed, TWO_WAYS],
  ['STALE_CANCEL', STALE_CANCEL, 'H', H3.sendResult, ['H3.sendResult']],
  ['STALE_CANCEL_UNCONSUMED', STALE_CANCEL_UNCONSUMED, 'H', H3.sendResult,
    ['H3.sendResult']],
  ['STALE_CANCEL_CALL', STALE_CANCEL_CALL, 'H', H3.unowed, ['H3.extra']],
  ['SLEEP_CANCEL', SLEEP_CANCEL, 'H', H3.unowed, ['H3.extra']],
  ['ID_NAMES_CANCEL', ID_NAMES_CANCEL, 'H', H3.unowed, TWO_WAYS],
  ['CANCEL_BY_FIBER', CANCEL_BY_FIBER, 'H', H3.unowed, TWO_WAYS],
  // H2 says twice that no fiber issues a cancel (its cause, and no
  // statement issues one), and H3 that nothing owes it (SINGLE_RULE).
  ['CANCEL_CAUSE_FIBER', CANCEL_CAUSE_FIBER, 'H', H2.by,
    ['H2.by', 'H2.stmt', 'H3.extra']],
  ['STALE_ATTACH', STALE_ATTACH, 'H', H3.unowed, ['H3.extra']],
  ['COMP_CANCEL', COMP_CANCEL, 'H', H3.unowed, ['H3.extra']],
  ['RELEASE_BY_OTHER', RELEASE_BY_OTHER, 'H', H4.holder, ['H4.holder']],
  ['REGION_RELEASE_30363', REGION_RELEASE_30363, 'H', H4.interrupt,
    ['H4.interrupt']],
];

// #62 (S14(d), H1, H4, H6).
const FAIL_62 = [
  ['OUTCOME_FIRST_LOST', OUTCOME_FIRST_LOST, 'S14d', LOST_MSG, ['lost']],
  ['RELEASED_AFTER_HEAD', RELEASED_AFTER_HEAD, 'S14d', LOST_MSG, ['lost']],
  ['OWN_FIBER_OTHER_OP', OWN_FIBER_OTHER_OP, 'S14d', LOST_MSG, ['lost']],
  ['RELEASED_NO_TURN', RELEASED_NO_TURN, 'S14d', LOST_MSG, ['lost']],
  ['CONSUME_BEFORE_RELEASE', CONSUME_BEFORE_RELEASE, 'H', H1.place,
    ['H1.place']],
  ['CONSUME_BEFORE_RELEASE_LATER', CONSUME_BEFORE_RELEASE_LATER, 'S14d',
    LOST_MSG, ['lost']],
  ['WRONG_DELIVERY_FIBER', WRONG_DELIVERY_FIBER, 'H', H6.holder,
    ['H6.deliver']],
  ['WRONG_DELIVERY_FIBER', WRONG_DELIVERY_FIBER, 'S14d', LOST_MSG, ['lost']],
  ['OTHER_FIBER_RELEASES', OTHER_FIBER_RELEASES, 'S14d', LOST_MSG, ['lost']],
  ['OTHER_FIBER_RELEASES_C1', OTHER_FIBER_RELEASES_C1, 'S14d', LOST_MSG,
    ['lost']],
  // f1's race release names c1, so f1 also keeps s4 into closing (H5),
  // and the release names no loser of the race f1 won (de-21, F3).
  ['OTHER_FIBER_RELEASES_C1', OTHER_FIBER_RELEASES_C1, 'H', H4.holder,
    ['H4.holder', 'H4.race', 'H5.closing', 'H5.race']],
];

// #62, continued: the cuts, the region and the daemon's compensation.
const FAIL_62_CUTS = [
  ['CUT_PAST_OWN_SAMPLE', CUT_PAST_OWN_SAMPLE, 'S14d', LOST_MSG, ['lost']],
  ['INTERRUPTED_STILL_AWAITING', INTERRUPTED_STILL_AWAITING, 'S14d',
    LOST_MSG, ['lost']],
  ['CANCEL_INTERRUPTS_CHILD', CANCEL_INTERRUPTS_CHILD, 'H', H5.cancel,
    ['H5.cancel']],
  ['DAEMON_COMP_NOT_DAEMON', DAEMON_COMP_NOT_DAEMON, 'S14d', LOST_MSG,
    ['lost']],
  ['DAEMON_COMP_TURN_ABOVE', DAEMON_COMP_TURN_ABOVE, 'S14d', LOST_MSG,
    ['lost']],
  ['R_SUSPENDED_NO_TURN', R_SUSPENDED_NO_TURN, 'S14d', LOST_MSG, ['lost']],
  ['R_APPLIED_SUSPENDS', R_APPLIED_SUSPENDS, 'S14d', LOST_MSG, ['lost']],
  ['R_APPLIED_SUSPENDS', R_APPLIED_SUSPENDS, 'H', H6.missing, ['H6.owed']],
];

// Appendix A's histories.
const FAIL_APPENDIX_A = [
  ['RUN_WITHOUT_DEADLINE', RUN_WITHOUT_DEADLINE, 'H', H2.deadlineMissing,
    ['H2.deadline']],
  ['TWO_DEADLINES_SWAPPED', TWO_DEADLINES_SWAPPED, 'H', H1.deadline,
    ['H1.deadline', 'H2.deadline']],
  ['RACE_NO_CANCEL', RACE_NO_CANCEL, 'H', H3.output, ['H3.output']],
  ['RACE_NO_CANCEL', RACE_NO_CANCEL, 'S15', S15_MSG, ['output']],
  ['REGION_RELEASE', REGION_RELEASE, 'H', H4.interrupt, ['H4.interrupt']],
  ['TIMEOUT_IN_409', TIMEOUT_IN_409, 'H', H5.timeout, ['H5.timeout']],
  ['APPLIED_NO_DELIVERY', APPLIED_NO_DELIVERY, 'H', H6.missing,
    ['H6.owed']],
  ['REFUSED_THEN_DELIVERED', REFUSED_THEN_DELIVERED, 'H', H6.latched,
    ['H6.latch', 'H6.deliver']],
  ['REFUSED_EARLY', REFUSED_EARLY, 'H', H6.refused, ['H6.refused']],
  ['LATCH_THEN_DELIVER', LATCH_THEN_DELIVER, 'H', H6.latched, ['H6.latch']],
  ['LATCH_THEN_START', LATCH_THEN_START, 'H', H6.latched, ['H6.latch']],
  ['RACE_RELEASES_CALL', RACE_RELEASES_CALL, 'H', H4.interrupt,
    ['H4.interrupt']],
  // The root's interrupt is also a root event after f1's exit interrupt.
  ['CANCEL_AFTER_EXIT', CANCEL_AFTER_EXIT, 'H', H5.cancelAfterExit,
    ['H5.cancel', 'H5.exit']],
  ['CANCEL_AFTER_EXIT', CANCEL_AFTER_EXIT, 'S13', S13_MSG.afterExit,
    ['part1']],
];

// Appendix A's histories, continued: closing, races, turns and links.
const FAIL_APPENDIX_A_2 = [
  ['NO_CLOSING_INTERRUPT', NO_CLOSING_INTERRUPT, 'H', H5.closingMissing,
    ['H5.closing']],
  ['OUTPUT_BEFORE_RELEASES', OUTPUT_BEFORE_RELEASES, 'H', H4.sameTurn,
    ['H4.sameTurn']],
  ['NO_LOCAL_TURN', NO_LOCAL_TURN, 'H', H1.noLocal, ['H1.local']],
  ['EXIT_BEFORE_FINALIZER', EXIT_BEFORE_FINALIZER, 'H', H4.exit,
    ['H4.exit']],
  ['RACES_GROUPED', RACES_GROUPED, 'H', H5.racePair, ['H5.race']],
  ['FOREIGN', FOREIGN, 'H', H1.foreign, ['H1.foreign']],
  ['FALSE_MISMATCH', FALSE_MISMATCH, 'H', H1.mismatch, ['H1.mismatch']],
  ['DEADLINE_TURN', DEADLINE_TURN, 'H', H1.cause, ['H1.cause']],
  ['EARLY_EXIT', EARLY_EXIT, 'H', H5.rootAfterExit, ['H5.exit']],
  ['INTERIM_CANCEL', INTERIM_CANCEL, 'H', H3.unowed, ['H3.extra']],
  ['ID_TURN', ID_TURN, 'H', H1.cause, ['H1.cause']],
  ['TURN_AFTER_EXIT', TURN_AFTER_EXIT, 'H', H1.latch, ['H1.latch']],
  ['TURN_AFTER_VIOLATION', TURN_AFTER_VIOLATION, 'H', H1.latch,
    ['H1.latch']],
  ['VIOLATION_SKIPS_F1', VIOLATION_SKIPS_F1, 'H', H5.closingMissing,
    ['H5.closing']],
  ['LINK_DELIVERS', LINK_DELIVERS, 'H', H6.link, ['H6.link']],
  ['LINK_ELSEWHERE', LINK_ELSEWHERE, 'H', H1.link, ['H1.link']],
  ['LINK_TOO_LONG', LINK_TOO_LONG, 'H', H2.link, ['H2.link']],
  ['LINK_UNSPLIT', LINK_UNSPLIT, 'H', H2.stmt, ['H2.stmt']],
  ['LINK_MISSING', LINK_MISSING, 'H', H2.linkMissing, ['H2.link']],
  ['LINK_TWICE', LINK_TWICE, 'H', H2.linkTwice, ['H2.link']],
];

// Ruling 13's controls.
const FAIL_CONTROLS = [
  ['SAMPLE_OF_OTHER_TURN', SAMPLE_OF_OTHER_TURN, 'H', H1.owner,
    ['H1.sampleOwner']],
  ['TWO_LOCAL_TURNS', TWO_LOCAL_TURNS, 'H', H1.local, ['H1.local']],
  ['USED_BEFORE_ISSUE', USED_BEFORE_ISSUE, 'H', H7,
    ['H7', 'H4.holder', 'H4.exit']],
  ['DELIVER_WRONG_VALUE', DELIVER_WRONG_VALUE, 'H', H6.entry,
    ['H6.deliver']],
  ['DELIVER_WRONG_OP', DELIVER_WRONG_OP, 'H', H6.entry, ['H6.deliver']],
  // The root still holds r1 at closing's turn, uninterrupted (H5).
  ['OUTPUT_STILL_HELD', OUTPUT_STILL_HELD, 'H', H4.output,
    ['H4.output', 'H5.closing']],
  ['CLOSING_NON_DAEMON', CLOSING_NON_DAEMON, 'H', H5.closing,
    ['H5.closing']],
];

// Existing fixtures whose verdict moved (listed in the handoff), and the
// review mxm8hhtg-o1o67i's histories.
const FAIL_MOVED_AND_REVIEW = [
  // A race release with no race interrupt before it breaks H5's pairing.
  ['B-S15 released by race', editExitRelease(releasedByRace), 'H', H4.race,
    ['H4.race', 'H5.race']],
  ['CUT_AFTER_SAMPLE + clock + consume', EXTRA.find(([id, h]) =>
    id === 'S13' && h.attempts[0].trace.at(-1).t === 'consume')[1], 'S13',
  S13_MSG.notInterrupted, ['part1']],
  // review mxm8hhtg-o1o67i
  ['EXIT_CALL_WARN', EXIT_CALL_WARN, 'S15', S15_MSG, ['owed', 'extra']],
  ['EXIT_CALL_WARN_CRASH', EXIT_CALL_WARN_CRASH, 'S15', S15_MSG, ['owed']],
  ['CANCEL_AFTER_WINDOW', CANCEL_AFTER_WINDOW, 'S15', S15_MSG,
    ['owed', 'extra']],
  ['EXIT_K1_OVERFLOW_CLOSES_F1', EXIT_K1_OVERFLOW_CLOSES_F1, 'H',
    H5.closing, ['H5.closing']],
  // The forged entry breaks H1's agreement with the journal and H6's: see
  // SINGLE_RULE below for each alone.
  ['FORGED_ENTRY', FORGED_ENTRY, 'H', H1.consume,
    ['H1.consume', 'H6.deliver']],
  ['POST_CUT_ISSUE', POST_CUT_ISSUE, 'H', H4.holder, ['H4.holder']],
  ['FREEZE_THEN_CANCEL', FREEZE_THEN_CANCEL, 'S13', S13_MSG.stopped,
    ['part1']],
  ['RELEASED_THEN_TURN', RELEASED_THEN_TURN, 'H', H6.dropped,
    ['H6.dropped']],
  ['CLOSING_SUSPENDED', CLOSING_SUSPENDED, 'H', H1.unclosed, ['H1.local']],
];

// Review mxmc49hd-1ndqi1. FORGED_CANCEL breaks H1's agreement with the
// journal and, with K1 taken from the journal, H5's cancel rule: see
// SINGLE_RULE for each alone.
const FAIL_REVIEW_3 = [
  ['FORGED_CANCEL', FORGED_CANCEL, 'H', H1.consume,
    ['H1.consume', 'H5.cancel']],
  ['FORGED_ID_VALUE', FORGED_ID_VALUE, 'H', H1.consume, ['H1.consume']],
  ['DUP_ID_ATTACH', DUP_ID_ATTACH, 'H', H3.unowed, ['H3.extra']],
];

// Review mxmdzhik-nccv3m. F1: a cancel on an id that is not the journal's
// first.
const FAIL_REVIEW_4 = [
  ['SECOND_ID_CANCEL', SECOND_ID_CANCEL, 'H', H3.unowed, ['H3.extra']],
  ['SECOND_ID_CANCEL', SECOND_ID_CANCEL, 'S15',
    'executor cancelled a call of a fiber it did not interrupt', ['extra']],
];

// de-21: the histories that do not decode (H0, ruling 3). Later rules
// take only decoded input, so removing the decoder is no control here
// (ruling 2): each case's control restores the faulty code in a scratch
// copy instead, and has no rules to remove (null). The missing-field
// controls and review mxmdzhik-nccv3m's F2 to F4 expect H0's message,
// with the path that failed.
// Review mxw08leq-tyoks6 F1: ISSUE55_A-S13 with attempt 1's journalIn
// entry 2 (the run r1) renamed "sample", so journalIn is no prefix of
// journalOut (HISTORY.md, "Attempt"). The journals of a fixture may share
// their arrays, so the entry is replaced in a new list.
const renamedIn = (x) => (x.idx === 2
  ? { ...x, cmd: { ...x.cmd, op: 'sample' } } : x);
const JOURNAL_IN_NOT_PREFIX = edit(ISSUE55['ISSUE55_A-S13'], (c) => {
  c.attempts[1].journalIn = c.attempts[1].journalIn.map(renamedIn);
});
const FAIL_DECODE_FIELDS = [
  ['NO_ISSUE_CAUSE', NO_ISSUE_CAUSE, 'H', H0('attempts.1.trace.5.cause')],
  ['NO_DELIVER_TURN', NO_DELIVER_TURN, 'H', H0('attempts.1.trace.22.turn')],
  ['NO_INTERRUPT_TURN', NO_INTERRUPT_TURN, 'H',
    H0('attempts.1.trace.23.turn')],
  ['NO_RELEASE_TURN', NO_RELEASE_TURN, 'H', H0('attempts.1.trace.24.turn')],
  ['RELEASE_CAUSE_UNKNOWN', RELEASE_CAUSE_UNKNOWN, 'H',
    H0('attempts.0.trace.5.cause')],
  ['INTERRUPT_CAUSE_UNKNOWN', INTERRUPT_CAUSE_UNKNOWN, 'H',
    H0('attempts.0.trace.12.cause')],
  ['SLEEPS_PROTO', SLEEPS_PROTO, 'H', H0('program.fibers.0.body.0.op')],
  ['CLOSING_UNDECLARED', CLOSING_UNDECLARED, 'H',
    H0('attempts.0.trace.15.fiber')],
  ['ISSUE_CAUSE_UNKNOWN', ISSUE_CAUSE_UNKNOWN, 'H',
    H0('attempts.0.trace.8.cause')],
  ['EVENT_TYPE_UNKNOWN', EVENT_TYPE_UNKNOWN, 'H', H0('attempts.0.trace.12')],
  ['END_KIND_UNKNOWN', END_KIND_UNKNOWN, 'H', H0('attempts.0.end.kind')],
];
const FAIL_DECODE_DE21 = [
  // de-21: the gate review's F1, and an OpName an object inherits.
  ['KIND_UNLISTED', KIND_UNLISTED, 'H', H0('attempts.0.trace.24.kind')],
  ['RACE_NO_OPS', RACE_NO_OPS, 'H', H0('program.fibers.0.body.4.ops')],
  ['SLEEPS_CONSTRUCTOR', SLEEPS_CONSTRUCTOR, 'H',
    H0('program.fibers.0.body.0.op')],
  // de-21, review mxuuxod1-uk8nkt F4 and F5: the H monitor decodes each
  // item before its frame reads it, and sees each event as it was given.
  ['NO_JOURNAL_IN', NO_JOURNAL_IN, 'H', H0('attempts.0.journalIn')],
  ['NO_END', NO_END, 'H', H0('attempts.0.end')],
  ['NULL_EVENT', NULL_EVENT, 'H', H0('attempts.0.trace.1')],
  ['POS_ON_EVENT', POS_ON_EVENT, 'H', H0(posPath)],
  // Review mxv0g2vn-axsiar, found by R17's wider mutations: entries are
  // numbered in journal order, and a consume carries the entry it names.
  ['JOURNAL_MISNUMBERED', JOURNAL_MISNUMBERED, 'H',
    H0('attempts.0.journalOut')],
  ['CONSUME_IDX_DIFFERS', CONSUME_IDX_DIFFERS, 'H',
    H0('attempts.0.trace.7')],
  ['DUPLICATE_OP', DUPLICATE_OP, 'H', H0('program')],
  ['JOURNAL_IN_NOT_PREFIX', JOURNAL_IN_NOT_PREFIX, 'H',
    H0('attempts.1.journalIn.2')],
];
const FAIL_DECODE = [...FAIL_DECODE_FIELDS, ...FAIL_DECODE_DE21]
  .map((row) => [...row, null]);

// de-21: the gate review's F2 and F3, and the known gaps whose fix makes
// a predicate reject.
const FAIL_DE21 = [
  ['RACE_AFTER_CANCEL', RACE_AFTER_CANCEL, 'H', H4.sameTurn,
    ['H4.sameTurn']],
  ['INTERRUPT_BEFORE_WINNER', INTERRUPT_BEFORE_WINNER, 'H', H5.raceLoser,
    ['H5.race']],
  ['BLOCKED_SECOND_ID', BLOCKED_SECOND_ID, 'S6',
    'blocked-handler violation while something is pending', null],
  ['CLOSING_SECOND_ID', CLOSING_SECOND_ID, 'S23',
    'output before a closing cancel was issued', null],
];

// Must fail: [name, history, check, message, rules whose removal lets the
// check accept it, or null where none can], every group above in order.
// The rules are H's (hrule.mjs) or a statement's parts.
const MUST_FAIL = [...FAIL_61_S13, ...FAIL_61_H, ...FAIL_62, ...FAIL_62_CUTS,
  ...FAIL_APPENDIX_A, ...FAIL_APPENDIX_A_2, ...FAIL_CONTROLS,
  ...FAIL_MOVED_AND_REVIEW, ...FAIL_REVIEW_3, ...FAIL_REVIEW_4,
  ...FAIL_DECODE, ...FAIL_DE21];

// Where a must-fail case breaks more than one rule, removing all but one
// leaves that one rejecting it, with its own message: [name, history,
// rules removed, message].
const twoWays = ([name, h]) => [[name, h, ['H3.extra'], H3.missing],
  [name, h, ['H3.id'], H3.unowed]];
const SINGLE_RULE = [
  ['FORGED_CANCEL', FORGED_CANCEL, ['H1.consume'], H5.cancel],
  ['FORGED_CANCEL', FORGED_CANCEL, ['H5.cancel'], H1.consume],
  ['FORGED_ENTRY', FORGED_ENTRY, ['H1.consume'], H6.entry],
  ['FORGED_ENTRY', FORGED_ENTRY, ['H6.deliver'], H1.consume],
  ['CANCEL_CAUSE_FIBER', CANCEL_CAUSE_FIBER, ['H2.stmt', 'H3.extra'], H2.by],
  ['CANCEL_CAUSE_FIBER', CANCEL_CAUSE_FIBER, ['H2.by', 'H3.extra'], H2.stmt],
  ['CANCEL_CAUSE_FIBER', CANCEL_CAUSE_FIBER, ['H2.by', 'H2.stmt'],
    H3.unowed],
  ...FAIL_61_H.filter((row) => row[4] === TWO_WAYS).flatMap(twoWays),
];
MUST_FAIL.forEach(([name, h, id, msg]) => {
  EXTRA.push([id, h]);
  MESSAGES.push([name, h, id, msg]);
});
// The fixture runner's pair for H (ruling 21).
CASES.H = [K4_TIMEOUT_FIRST, D10_NO_ATTACH];

// --------------------------------------------------- pair predicates

const PAIR_CASES = {
  S1: [[CRASH, LIVE], [CRASH, edit(LIVE, (h) => { h.attempts[0].trace[4] = T.draw(8); })]],
  S2: [[CRASH, LIVE], [LIVE, edit(LIVE, (h) => {
    h.attempts[0].journalOut[2].cmd = { c: 'sleep', op: 'r1', ms: 1 };
  })]],
  S3: [[CRASH, LIVE], [LIVE, edit(LIVE, (h) => {
    h.attempts[0].trace[4] = T.violation('other');
  })]],
  S10: [[CRASH, LIVE], [LIVE, edit(LIVE, (h) => { h.attempts[0].trace[4] = T.draw(9); })]],
};

const LATE_CANCEL = edit(RUN, (h) => {
  const a = h.attempts[0];
  a.journalOut.splice(6, 0, { ...X(), idx: 6 });
  a.journalOut[7].idx = 7;
  a.trace.push(T.consume(6));
  a.end.at += 1;
});

// Fills the contents HISTORY.md puts on `issue` (cmd) and `consume` (entry)
// from the journals, as the model records them. A command lost to a crash is
// looked up in a later attempt's journal at the same index.
// A fixture that sets its own command (a mismatch) or its own consumed
// entry (FORGED_ENTRY) keeps it.
const fillIssue = (e, entry) => {
  if (e.cmd === undefined && entry?.e === 'cmd') e.cmd = entry.cmd;
};
const fillConsume = (e, entry) => {
  if (e.entry === undefined && entry) e.entry = entry;
};
// A history that does not decode (no attempts, a null event) is left as it
// is where it lacks what the filling reads, so that H0, not this helper,
// judges it (review mxuuxod1-uk8nkt F4 and F6).
const fillContents = (find) => (e) => {
  if (e === null || typeof e !== 'object') return;
  if (e.t === 'issue') fillIssue(e, find(e.cmdIdx));
  if (e.t === 'consume') fillConsume(e, find(e.entryIdx));
};
const fillAttempt = (c) => (a, k) => {
  const find = (idx) => [a, ...c.attempts.slice(k + 1)]
    .map((x) => x.journalOut?.find((e) => e.idx === idx)).find(Boolean);
  a.trace?.forEach(fillContents(find));
};
const withContents = (h) => edit(h, (c) => {
  if (Array.isArray(c.attempts)) c.attempts.forEach(fillAttempt(c));
});

// Review mxv0g2vn-axsiar's mutants of the seed corpus, built from the
// seeds as agreement.test.mjs builds them (with contents, end.at kept).
// `field` sets one field of event `pos` of attempt `a`; `under` names the
// object below the event that holds it, if any.
const seedOf = (h) => withContents(h);
const setField = (h, a, pos, key, v, under = null) =>
  edit(seedOf(h), (c) => {
    const e = c.attempts[a].trace[pos];
    (under ? e[under] : e)[key] = v;
  });
const movedSeed = (h, from, to) => edit(seedOf(h), (c) => {
  const t = c.attempts[0].trace;
  t.splice(to, 0, ...t.splice(from, 1));
});
const B_S15 = ISSUE55['ISSUE55_B-S15'];
const C_S13 = ISSUE55['ISSUE55_C-S13'];
// F3: RETAINED's consume of entry 7 moved to the trace's start. F4: the
// call that ISSUE55_B-S15's attempt 1 issues renamed. F5: an issue's
// cmdIdx changed to another index of the journal. F6: EXIT_CALL's
// executor cancel recorded at the journal index of the call itself.
const REVIEW_6_HISTORIES = {
  RETAINED_CONSUME_FIRST: movedSeed(RETAINED, 18, 0),
  B_S15_CALL_RENAMED: setField(B_S15, 1, 10, 'op', 'zz9', 'cmd'),
  C_S13_DEADLINE_IDX: setField(C_S13, 0, 9, 'cmdIdx', 3),
  C_S13_ISSUE_IDX: setField(C_S13, 1, 6, 'cmdIdx', 3),
  EXIT_CALL_CANCEL_IDX: setField(EXIT_CALL, 0, 8, 'cmdIdx', 0),
};
// Seed `h` with journal command `idx`'s op renamed `op` in every journal
// that holds it, as the persisted journal is one list.
const journalOp = (h, idx, op) => edit(seedOf(h), (c) => c.attempts
  .flatMap((a) => [...a.journalIn, ...a.journalOut])
  .filter((x) => x.idx === idx && x.e === 'cmd')
  .forEach((x) => { x.cmd.op = op; }));
// The mutants R17's wider mutations found, at 20 and 150 runs.
const R17_FOUND = {
  // A release, and a delivery, of an op named "sample", which the clock
  // sample's command issued first.
  RELEASE_NAMED_SAMPLE: setField(CUT_KILLED, 1, 12, 'op', 'sample'),
  DELIVER_NAMED_SAMPLE: setField(DAEMON_COMP_UNFINISHED, 0, 19, 'op',
    'sample'),
  // R17's long run: CHAIN with trace event 15 moved two places later,
  // after its last delivery.
  CHAIN_EVENT_LATE: movedSeed(CHAIN, 15, 17),
  // R17's long run: attempt 1's consume of cancel entry 7 copied to the
  // start of attempt 0, whose journal has no entry 7.
  C_S13_CANCEL_COPIED: edit(seedOf(C_S13), (c) => {
    c.attempts[0].trace.unshift({ t: 'consume', entryIdx: 7,
      entry: { e: 'cancel', idx: 7 } });
  }),
  // R17's long run: the journal's command 2 (the run r1) renamed "sample".
  B_S15_JOURNAL_SAMPLE: journalOp(B_S15, 2, 'sample'),
  // R17's fixed run: ISSUE55_C-S15's journal command 3 (the run r1) named
  // as the call c1.
  C_S15_JOURNAL_OP: journalOp(ISSUE55['ISSUE55_C-S15'], 3, 'c1'),
  // ISSUE55_C-S15's attempt 1 cut at 9, before its executor cancel.
  C_S15_CUT_9: edit(seedOf(ISSUE55['ISSUE55_C-S15']), (c) => {
    c.attempts[1].end.at = 9;
  }),
};
// Review mxv3tajo-lzwp5b. F1: TWO_RACES with an issue's cmdIdx changed to
// the index of another sleep, which stays the sleep its first issue named.
// F3: S17's bad case with its consume of entry 7 moved to the trace's
// start; the S17 monitor at 795d27d judged the entry from the trace.
const REVIEW_7 = {
  TWO_RACES_IDX_5_2: setField(TWO_RACES, 0, 5, 'cmdIdx', 2),
  TWO_RACES_IDX_7_2: setField(TWO_RACES, 0, 7, 'cmdIdx', 2),
  TWO_RACES_IDX_7_4: setField(TWO_RACES, 0, 7, 'cmdIdx', 4),
  S17_CONSUME_FIRST: movedSeed(CASES.S17[1], 18, 0),
};
const R6 = { ...REVIEW_6_HISTORIES, ...R17_FOUND, ...REVIEW_7 };
const replaceOutputZero = (h) => {
  const replacement = { e: 'output', idx: 0, outcome: { kind: 'success' } };
  const replace = (j) => { if (j.length) j[0] = replacement; };
  const replaceConsume = (e) => {
    if (e.t === 'consume' && e.entryIdx === 0) e.entry = replacement;
  };
  const replaceAttempt = (a) => {
    replace(a.journalIn);
    replace(a.journalOut);
    a.trace.forEach(replaceConsume);
  };
  h.attempts.forEach(replaceAttempt);
};
const S13_OUTPUT_0 = edit(seedOf(S13_30363), replaceOutputZero);
const replaceRunConsume = (h) => {
  const isResult = (e) => e.t === 'consume' && e.entryIdx === 3;
  const consume = h.attempts[0].trace.find(isResult);
  consume.entry = { e: 'output', idx: 3, outcome: { kind: 'success' } };
};
const RUN_CONSUME_OUTPUT = edit(seedOf(RUN), replaceRunConsume);
// The rename mutant changes the first sample's shared command. The later
// attempt's journalIn still carries the original sample.
const renameFirstSample = (h) => {
  const firstIssue = (e) => e.t === 'issue';
  h.attempts[0].trace.find(firstIssue).cmd.op = 'undeclared';
};
const CRASH_RENAMED_SAMPLE = edit(seedOf(CRASH), renameFirstSample);
// [name, history, check, the predicate's message or null for accept]
const REVIEW_6 = [
  ['RETAINED_CONSUME_FIRST', R6.RETAINED_CONSUME_FIRST, 'S25',
    'warning names a settled run'],
  ['RETAINED_CONSUME_FIRST', R6.RETAINED_CONSUME_FIRST, 'S26',
    'warning names a settled run'],
  ['B_S15_CALL_RENAMED', R6.B_S15_CALL_RENAMED, 'S15', null],
  ['C_S13_DEADLINE_IDX', R6.C_S13_DEADLINE_IDX, 'H',
    'H2: deadline sleep does not fit its run'],
  ['C_S13_ISSUE_IDX', R6.C_S13_ISSUE_IDX, 'H', null],
  ['EXIT_CALL_CANCEL_IDX', R6.EXIT_CALL_CANCEL_IDX, 'S11',
    'command issued after closing latched'],
  ['EXIT_CALL_CANCEL_IDX', R6.EXIT_CALL_CANCEL_IDX, 'S23',
    'command issued after closing latched'],
  ['RELEASE_NAMED_SAMPLE', R6.RELEASE_NAMED_SAMPLE, 'H',
    'H4: release of an operation the fiber does not hold'],
  ['DELIVER_NAMED_SAMPLE', R6.DELIVER_NAMED_SAMPLE, 'H',
    "H6: delivery does not match its turn's entry"],
  ['C_S15_CUT_9', R6.C_S15_CUT_9, 'S15', null],
  ['C_S15_JOURNAL_OP', R6.C_S15_JOURNAL_OP, 'S4', null],
  ['CHAIN_EVENT_LATE', R6.CHAIN_EVENT_LATE, 'S8.P5',
    'L above true time + E + leads'],
  ['C_S13_CANCEL_COPIED', R6.C_S13_CANCEL_COPIED, 'S14b', null],
  ['B_S15_JOURNAL_SAMPLE', R6.B_S15_JOURNAL_SAMPLE, 'H',
    'H1: journal turn caused by an entry that is no cause'],
  ['TWO_RACES_IDX_5_2', R6.TWO_RACES_IDX_5_2, 'H', null],
  ['TWO_RACES_IDX_7_2', R6.TWO_RACES_IDX_7_2, 'H', null],
  ['TWO_RACES_IDX_7_4', R6.TWO_RACES_IDX_7_4, 'H', null],
  ['S17_CONSUME_FIRST', R6.S17_CONSUME_FIRST, 'S17', null],
];

// ------------------------------------------ S2 and the journal (de-24)

// Seed `h` with event `pos` of attempt `a` replaced by `change` of a copy:
// the same event object may also stand in another attempt's trace.
const withEvent = (h, a, pos, change) => edit(seedOf(h), (c) => {
  const t = c.attempts[a].trace;
  t[pos] = change({ ...t[pos] });
});
const setIdx = (cmdIdx) => (e) => ({ ...e, cmdIdx });
const setCmd = (key, v) => (e) => ({ ...e, cmd: { ...e.cmd, [key]: v } });
const setFiber = (fiber, next) => (e) => ({ ...next(e), fiber });
// Seed `h` with entry `idx` replaced in every journal by a copy whose
// command has `key` set to `v`. The events keep the command they carry,
// which is often the entry's own object.
const swapEntry = (idx, key, v) => (j) => j.forEach((x, k) => {
  if (x.idx === idx && x.e === 'cmd') {
    j[k] = { ...x, cmd: { ...x.cmd, [key]: v } };
  }
});
const withEntry = (h, idx, key, v) => edit(seedOf(h), (c) => {
  const swap = swapEntry(idx, key, v);
  c.attempts.forEach((x) => { swap(x.journalIn); swap(x.journalOut); });
});
// FROZEN_SDK's sdkIssue, at trace position 8.
const sdkAs = (change) => withEvent(FROZEN_SDK, 0, 8, change);
const ISSUE_AFTER_END = edit(seedOf(EXIT_REABORT), (c) => {
  c.attempts[0].trace.push({ ...T.fi(3, 'first'),
    cmd: { c: 'run', op: 'r1' } });
});
// The cut moved before the sdkIssue, and its entry 5 dropped.
const SDK_AFTER_END = edit(seedOf(FROZEN_SDK), (c) => {
  const a = c.attempts[0];
  a.journalOut = a.journalOut.slice(0, 5);
  a.end.at = 7;
});
const NOT_OWNER = 'command issued by a fiber that does not own it';
const OTHER_ISSUER = 'replay issues a journal command from another fiber';
// [what, history, want]: want is true for any rejection, a message for a
// rejection with that message, or null for an acceptance.
const S2_JOURNAL = [
  ['an sdkIssue whose index has no entry', sdkAs(setIdx(99)), true],
  ['an sdkIssue naming the entry of the run r1', sdkAs(setIdx(3)), true],
  ['a call whose entry has another op', withEntry(EXIT_CALL, 2, 'op', 'zz9'),
    true],
  ['a clock sample whose entry has another op',
    withEntry(RUN, 0, 'op', 'zz9'), true],
  ['a deadline sleep whose entry has another op',
    withEntry(DEADLINE, 3, 'op', 'zz9'), true],
  ['EXIT_REABORT replaying an issue with no entry',
    withEvent(EXIT_REABORT, 1, 4, setIdx(99)), true],
  ['CLOSE_REABORT replaying an issue with no entry',
    withEvent(CLOSE_REABORT, 1, 4, setIdx(99)), true],
  ['an issue whose cmd differs only in c',
    withEvent(EXIT_RUN, 0, 4, setCmd('c', 'call')), true],
  ['an sdkIssue naming a cancel entry', sdkAs(setIdx(4)), true],
  ['CLOSING with c1 issued by f0 and renamed', withEvent(CLOSING, 0, 4,
    setFiber('f0', setCmd('op', 'zz9'))), NOT_OWNER],
  ['EXIT_REABORT replaying its sample from f0, renamed',
    withEvent(EXIT_REABORT, 1, 1, setFiber('f0', setCmd('op', 'zz9'))),
    OTHER_ISSUER],
  ['an issue after end.at with no entry', ISSUE_AFTER_END, null],
  ['an sdkIssue after end.at with no entry', SDK_AFTER_END, null],
];

// An extra case's name, ending with its must-fail name if it has one.
const extraName = ([id, bad], k) => {
  const row = MUST_FAIL.find((m) => m[1] === bad && m[2] === id);
  return [`extra${k}:${id}${row ? `:${row[0]}` : ''}`, bad];
};

const caseHistories = ([id, [good, bad]]) =>
  [[`${id}:good`, good], [`${id}:bad`, bad]];
const acceptName = ([id, good], k) => [`accept${k}:${id}`, good];
const pairHistories = ([id, pairs]) => {
  const pairName = (h, k) => [`pair:${id}:${k}`, h];
  return pairs.flat().map(pairName);
};
const prefixName = (prefix) => ([name, h]) => [`${prefix}:${name}`, h];
/** Every hand-built history in this file, by name, for monitors.test.mjs. */
export const HISTORIES_RAW = [
  ...Object.entries(VALID),
  ...Object.entries(CASES).flatMap(caseHistories),
  ...EXTRA.map(extraName),
  ...ACCEPT_ONLY.map(acceptName),
  ...Object.entries(PAIR_CASES).flatMap(pairHistories),
  ['LATE_CANCEL', LATE_CANCEL],
  ...NAMED_PASS.map(prefixName('named')),
  ...REVIEW_5.map(prefixName('review5')),
  ...Object.entries(R6).map(prefixName('review6')),
  ['S13_OUTPUT_0', S13_OUTPUT_0],
];
export const HISTORIES = HISTORIES_RAW.map(([name, h]) =>
  [name, withContents(h)]);
/** New histories that H rejects, judged under de-21 R19. */
export const REJECTED_HISTORIES = [
  ['RUN_CONSUME_OUTPUT', RUN_CONSUME_OUTPUT],
  ['CRASH_RENAMED_SAMPLE', CRASH_RENAMED_SAMPLE],
];
/**
 * The valid seed corpus for agreement.test.mjs (ruling 4): every history
 * that all predicates must accept, with its contents, apart from
 * HISTORIES, which holds the negative cases too.
 */
export const SEEDS = Object.entries(VALID).map(([name, h]) =>
  [name, withContents(h)]);
/**
 * Histories whose operations are named after properties of
 * Object.prototype, for ruling 6's lookup test of the monitors' tables.
 */
export const LOOKUP_CASES = [['SLEEPS_CONSTRUCTOR', SLEEPS_CONSTRUCTOR],
  ['SLEEPS_PROTO', SLEEPS_PROTO]].map(([name, h]) =>
  [name, withContents(h)]);
/** Each history whose rejection must give a named message, as
 * [name, history with contents, predicate id, message, rules]. */
export const MESSAGE_CASES = MESSAGES.map(([name, h, id, msg]) =>
  [name, withContents(h), id, msg,
    MUST_FAIL.find((m) => m[0] === name && m[2] === id)?.[4] ?? null]);

// --------------------------------------------------------- runner

// The run's report. Lines are held to the end: all are printed when every
// check passes, and only the failures otherwise, each on one line, so a
// long run with many failures still shows every one of them.
const reporter = () => {
  const lines = [];
  const report = (ok, label, extra = '') => {
    const text = `${ok ? 'ok  ' : 'FAIL'} ${label}${extra}`;
    lines.push({ ok, text: text.split('\n')[0].slice(0, 200) });
  };
  const failures = () => lines.filter((l) => !l.ok).length;
  const print = () => {
    const n = failures();
    lines.filter((l) => !n || !l.ok).forEach((l) => console.log(l.text));
    console.log(n ? `\n${n} failure(s)` : '\nall passed');
    process.exit(n ? 1 : 0);
  };
  return { report, failures, print };
};

const predById = new Map(predicates.map((p) => [p.id, p]));
const checkOf = (id) => predById.get(id).check;
// Every check reads a history with the contents the format requires on
// `issue` and `consume` (de-21: H0 decodes them), filled in from the
// journals as the model records them; a fixture that sets its own keeps it.
const runCheck = (check, h) => {
  try { return { result: check(withContents(h)) }; } catch (error) {
    return { error };
  }
};
// The detail shown with a verdict: the error, else `show` of the result.
const shown = (r, show) => (r.error ? `: ${r.error.stack ?? r.error}`
  : show(r.result));
const asJson = (x) => (x ? `: ${JSON.stringify(x)}` : '');
const asMsg = (x) => (x ? `: ${x.msg}` : ': accepted');

const expectAccept = (R, check, h, label) => {
  const r = runCheck(check, h);
  R.report(!r.error && r.result === null, label, shown(r, asJson));
};
const expectReject = (R, check, h, label) => {
  const r = runCheck(check, h);
  R.report(!r.error && r.result !== null, label, shown(r, asMsg));
};
const expectMessage = (R, check, h, msg, label) => {
  const r = runCheck(check, h);
  R.report(!r.error && r.result?.msg === msg, `${label} "${msg}"`,
    shown(r, (x) => `: got ${x?.msg}`));
};

// Every valid history, with issue and consume contents, through every
// predicate.
const validRuns = () => Object.entries(VALID)
  .flatMap(([name, h]) => predicates.map((p) => [name, h, p]));
const validStep = (R) => {
  const before = R.failures();
  validRuns().forEach(([name, h, p]) => {
    const r = runCheck(p.check, h);
    if (!r.error && !r.result) return;
    R.report(false, `${p.id} accepts valid ${name}`, shown(r, asJson));
  });
  R.report(R.failures() === before, `all ${predicates.length} predicates`
    + ` accept all ${Object.keys(VALID).length} valid histories`);
};

// One accepted and one rejected history per predicate, then the extras
// and the named messages.
const casePair = (R) => (p) => {
  const pair = CASES[p.id];
  if (!pair) { R.report(false, `${p.id} has no test case`); return; }
  expectAccept(R, p.check, pair[0], `${p.id} accepts`);
  expectReject(R, p.check, pair[1], `${p.id} rejects`);
};
const caseStep = (R) => {
  predicates.forEach(casePair(R));
  ACCEPT_ONLY.forEach(([id, good]) =>
    expectAccept(R, checkOf(id), good, `${id} accepts extra case`));
  EXTRA.forEach(([id, bad]) =>
    expectReject(R, checkOf(id), bad, `${id} rejects extra case`));
  MESSAGES.forEach(([name, h, id, msg]) =>
    expectMessage(R, checkOf(id), h, msg, `${id} rejects ${name} with`));
};

// Gate integrity (rulings 2 and 13): with the rules a must-fail case
// relies on removed, the check that rejected it accepts it.
const removalStep = (R) => MUST_FAIL.forEach(([name, h, id, , rules]) => {
  if (rules === null) return;
  const without = predicatesModule.withoutRules?.(id, rules);
  const label = `${id} without ${rules.join(', ')} accepts ${name}`;
  if (!without) { R.report(false, label, ': no withoutRules'); return; }
  expectAccept(R, without, h, label);
});
const singleRuleStep = (R) => SINGLE_RULE.forEach(([name, h, off, msg]) =>
  expectMessage(R, predicatesModule.withoutRules('H', off), h, msg,
    `H without ${off.join(', ')} still rejects ${name} with`));

// Must-pass histories that only some predicates must accept, and the
// known disagreements recorded with them (rulings 14 and 19).
const namedStep = (R) => {
  NAMED_PASS.forEach(([name, h, ids]) => ids.forEach((id) =>
    expectAccept(R, checkOf(id), h, `${id} accepts ${name}`)));
  KNOWN.forEach(([name, h, id, msg]) => expectMessage(R, checkOf(id), h,
    msg, `known disagreement: ${id} rejects ${name} with`));
};

// Ruling 2: each draft's wording rejects the must-pass histories it names.
const draftStep = (R) => {
  const subjects = { ...VALID, GENUINE_MISMATCH };
  DRAFTS.forEach(([wording, rejects, names]) => names.forEach((name) => {
    const h = subjects[name];
    R.report(!!h && h.attempts.some((a) => rejects(h, a)),
      `the draft "${wording}" rejects ${name}`);
  }));
};

const pairCase = (R) => (p) => {
  const cases = PAIR_CASES[p.id];
  if (!cases) { R.report(false, `pair ${p.id} has no test case`); return; }
  const [[a1, b1], [a2, b2]] = cases;
  const g = p.check(a1, b1);
  R.report(g === null, `pair ${p.id} accepts`, asJson(g));
  const b = p.check(a2, b2);
  R.report(b !== null, `pair ${p.id} rejects`, asMsg(b));
};
const pairStep = (R) => {
  pairPredicates.forEach(pairCase(R));
  const s1 = pairPredicates.find((p) => p.id === 'S1');
  R.report(s1.check(RUN, CRASH) === null,
    'pair predicates skip different programs');
};

const TAGS = [['CRASH', CRASH, ['end:crashed', 'end:output', 'replay']],
  ['TWO_CANCEL', TWO_CANCEL,
    ['cancel:unwinding', 'cancel:twice', 'compensation:send']],
  ['ORDER', ORDER, ['cancel:duringSample']],
  ['RETAINED', RETAINED, ['run:retained', 'race:loser', 'closing:wait']],
  ['UNSTARTED', UNSTARTED, ['run:unstartedRetained']],
  ['SLEEPS', SLEEPS, ['sleep:overlap']], ['CHAIN', CHAIN, ['sleep:chain']],
  ['FREEZE', FREEZE, ['freeze', 'end:retry']],
  ['DEADLINE', DEADLINE, ['deadline:fired']],
  ['ENDED', ENDED, ['end:ended']], ['KILLED', KILLED, ['end:killed']],
  ['SUSP', SUSP, ['end:suspended']], ['UNINT', UNINT, ['uninterruptible']],
  ['DROP', DROP, ['race:loser']],
  ['LATE_CANCEL', LATE_CANCEL, ['cancel:afterRootExit']]];
const boundaryStep = (R) => {
  TAGS.forEach(([name, h, want]) => {
    const got = [...boundaries(h)];
    const missing = want.filter((t) => !got.includes(t));
    R.report(missing.length === 0, `boundaries ${name}`,
      missing.length ? `: missing ${missing}` : '');
  });
  const lateCancel = withContents(LATE_CANCEL);
  R.report(predicates.every((p) => p.check(lateCancel) === null),
    'a cancel after the root exit is absorbed');
};

// Review mxuuxod1-uk8nkt F6: H judges a history without attempts by H0,
// without reading the missing field.
const noAttemptsStep = (R) => {
  expectMessage(R, checkOf('H'), NO_ATTEMPTS, H0('attempts'),
    'H rejects NO_ATTEMPTS with');
  // F9: extra10:S7 decodes, so it is in the statements' domain, and S7
  // still rejects it.
  const r = runCheck(checkOf('H'), NO_CAUSE_TURN);
  R.report(!r.error && !r.result?.msg?.startsWith('H0'),
    'extra10:S7 (NO_CAUSE_TURN) decodes', shown(r, asMsg));
  expectReject(R, checkOf('S7'), NO_CAUSE_TURN, 'S7 rejects NO_CAUSE_TURN');
};

// Review mxuzcp70-rd6nzt F1: H gives H0's message, never throws, on a
// history with several faults. A history that is not even an object is
// checked as it is: the filling of contents would read it.
const verdictOf = (check, h) => {
  try { return { result: check(h) }; } catch (error) { return { error }; }
};
const manyFaultsStep = (R) => MANY_FAULTS.forEach(([name, h, path]) => {
  const r = verdictOf(checkOf('H'), h === null ? h : withContents(h));
  R.report(!r.error && r.result?.msg === H0(path),
    `H rejects ${name} with "${H0(path)}"`, shown(r, asMsg));
});

// F3 to F5: the predicate's verdict on each of the review's mutants, and
// every predicate gives one without throwing.
const pinnedVerdict = (R, name, h, id, msg) => {
  if (id === null) return;
  const r = runCheck(checkOf(id), h);
  R.report(!r.error && (r.result?.msg ?? null) === msg,
    `${id} on ${name}: ${msg ?? 'accepts'}`, shown(r, asMsg));
};
const review5Step = (R) => REVIEW_5.forEach(([name, h, id, msg]) => {
  pinnedVerdict(R, name, h, id, msg);
  const threw = predicates.filter((p) => runCheck(p.check, h).error);
  R.report(threw.length === 0, `every predicate judges ${name}`,
    `: ${threw.map((p) => p.id).join(', ')} threw`);
});

// Review mxv0g2vn-axsiar F3 to F6: the predicate's verdict on each mutant;
// monitors.test.mjs and agreement.test.mjs hold the monitors to it.
const review6Step = (R) => REVIEW_6.forEach(([name, h, id, msg]) =>
  pinnedVerdict(R, name, h, id, msg));

const entryStep = (R) => {
  pinnedVerdict(R, 'S13_OUTPUT_0', S13_OUTPUT_0, 'H', null);
  pinnedVerdict(R, 'S13_OUTPUT_0', S13_OUTPUT_0, 'S23',
    'exit after a cancellation reported the wrong outcome');
  pinnedVerdict(R, 'RUN_CONSUME_OUTPUT', RUN_CONSUME_OUTPUT, 'H',
    'H1: consumed entry differs from the journal');
  pinnedVerdict(R, 'CRASH_RENAMED_SAMPLE', CRASH_RENAMED_SAMPLE, 'H',
    'H0: history does not decode at attempts.1.journalIn.0');
};

// de-24: S2's predicate and monitor alike judge each fixture of
// S2_JOURNAL as it wants, and each fixture decodes, so that both judge it.
const s2Monitor = monitors.find((m) => m.id === 'S2');
const monitorS2 = (h) => s2Monitor.verdict(streamOf(h)
  .reduce(s2Monitor.step, s2Monitor.init()));
const fits = (want, got) => (want === null ? got === null
  : got !== null && (want === true || got.msg === want));
const wanted = (want) => {
  if (want === null) return 'accepts';
  return want === true ? 'rejects' : `rejects with "${want}"`;
};
const s2Fixture = (R) => ([what, h, want]) => {
  R.report(historyFailure(h) === null, `S2 fixture decodes: ${what}`);
  const judge = ([half, got]) => R.report(fits(want, got),
    `S2's ${half} ${wanted(want)} ${what}`, asMsg(got));
  [['predicate', checkOf('S2')(h)], ['monitor', monitorS2(h)]]
    .forEach(judge);
};
const s2JournalStep = (R) => S2_JOURNAL.forEach(s2Fixture(R));

// de-24's sweep (s2.sweep.mjs) over HISTORIES and SEEDS, with its floors:
// the least number of mutants that decode, by kind and event type.
const SWEEP_FLOORS = { 'index issue': 488, 'index sdkIssue': 8,
  'event issue': 632, 'event sdkIssue': 16,
  'entry issue': 632, 'entry sdkIssue': 16 };
const sweepStep = (R) => {
  const { counts, problems } = sweepS2([...HISTORIES, ...SEEDS]);
  problems.forEach((p) => R.report(false, `sweep: ${p}`));
  const atFloor = ([key, floor]) => {
    const n = counts[key] ?? 0;
    console.log(`sweep: ${n} ${key} mutants decode (floor ${floor})`);
    R.report(n >= floor, `sweep: at least ${floor} ${key} mutants`, `: ${n}`);
  };
  Object.entries(SWEEP_FLOORS).forEach(atFloor);
  R.report(problems.length === 0, 'sweep: S2 rejects every mutant');
};

const main = () => {
  const R = reporter();
  const runStep = (step) => step(R);
  [validStep, caseStep, removalStep, singleRuleStep, namedStep, draftStep,
    pairStep, boundaryStep, noAttemptsStep, manyFaultsStep, review5Step,
    review6Step, entryStep, s2JournalStep, sweepStep].forEach(runStep);
  R.print();
};

const isMain = process.argv[1]
  && import.meta.url === pathToFileURL(process.argv[1]).href;
if (isMain) main();
