# The history interface

Revised 2026-11-24 after the first joint run: `release` events, a turn's cause index,
`entered: null`, the retryable root exit and the mismatch detail. Revised again: closure lifecycle
events, `done`, entry and command contents on `consume` and `issue`, and the event stream.
Revised 2026-12-12 (#61, #62, #63): recorded causes. `issue` names its cause; `deliver`,
`interrupt` and `release` name their turn; the interrupt cause `exit`; "Why each event
happened" states how each field is derived and what it must agree with.

The step 7 check (#48, comment 7144185705) has three parts that import nothing from one another:
the environment model, the executor model, and the predicates. The first two together produce one
history per program and schedule. The predicates read only the history. This file fixes its shape.
A history is plain JSON data.

## Program

`history.program` is the handler as written, which an observer may read.

```
Program  = { fibers: Fiber[] }             // fibers[0] is the root
Fiber    = { id: "f0" | "f1", daemon: boolean, body: Stmt[] }
Stmt     =
  | { s: "run",   op: OpName, behaviour: Behaviour, deadline?: 1 | 2 }
  | { s: "sleep", op: OpName, ms: 0 | 1 | 2 | 3 }
  | { s: "call",  op: OpName, result: "ok" | "terminal" }
  | { s: "await", op: OpName }
  | { s: "race",  ops: [OpName, OpName] }  // the loser's operation is released
  | { s: "fork",  fiber: "f1" }
  | { s: "uninterruptible", body: Stmt[] }
  | { s: "ensuring", body: Stmt[], finalizer: Stmt[] }
  | { s: "clock" } | { s: "draw" }
  | { s: "return" } | { s: "fail", kind: "terminal" | "retryable" }
OpName    = string                         // unique per program text (see H0), e.g. "r1", "s1"
Behaviour = "ok" | "terminal" | "retryable" | "honour" | "ignoreOk" | "ignoreRetryable" | "mapAbort"
```

Behaviours: `honour` settles with the abort as soon as its signal is aborted and otherwise
succeeds; `ignoreOk` and `ignoreRetryable` ignore the signal; `mapAbort` rejects with an error of
its own when aborted and otherwise succeeds.

## Invocation

```
History = {
  program: Program,
  attempts: Attempt[],              // in order; the last one ends the invocation or the bound
  outcome: Outcome | null,          // the invocation's final outcome, null if no attempt decided one
  children: Child[],                // child invocations, across attempts
}
Outcome = { kind: "success" | "terminal" | "cancelled" | "defect", detail?: string }
// A root that fails retryably reports kind "retryable" in its rootExit event only;
// its attempt ends "retry" and no Output is written.
```

## Attempt

```
Attempt = {
  n: number,                        // 0, 1, ...
  journalIn: Entry[],               // the persisted journal when the attempt starts (its replay prefix)
  journalOut: Entry[],              // the persisted journal when it ends; journalIn is a prefix of it
  trace: Event[],                   // what handler code and outside observers saw, in order
  effects: Effect[],                // one entry per closure execution in this attempt
  end: End,
}
End = { kind: "output" | "suspended" | "ended" | "crashed" | "killed" | "retry",
        at: number,                  // index in trace after which the attempt ended
        detail?: "mismatch" }        // a replay that issued a different command
```

`retry` is an attempt ended by a retryable failure the executor returned to the SDK (the freeze,
§7.4). `ended` is Restate's abort timeout. `output` is an attempt that wrote Output.

## Journal entries

```
Entry =
  | { e: "cmd",    idx: number, cmd: Cmd }
  | { e: "notif",  idx: number, of: number, value: Value }      // `of` is the command's idx
  | { e: "cancel", idx: number }                                // a cancel signal
  | { e: "output", idx: number, outcome: Outcome }
Cmd =
  | { c: "run",    op: OpName | "sample" | "deadline" }
  | { c: "sleep",  op: OpName | "deadline", ms: number }       // one link
  | { c: "call",   op: OpName }
  | { c: "send",   op: OpName, key: string }
  | { c: "attach", op: OpName, target: string }                // target is the send's key
  | { c: "cancelCall", target: number, by: "executor" | "sdk" } // target is the call or send cmd idx
Value =
  | { ok: unknown }                                            // a sample's ok is its reading
  | { terminal: string }                                       // includes "aborted" and "409"
  | { invocationId: string }                                   // a call's or send's id notification
```

Entries are numbered in journal order. A retryable failure is never an entry.

The `cmdIdx` of an `issue` or `sdkIssue` event is the journal index of its command's `cmd` entry,
and the `cmd` in that entry equals the event's. The rule has two exceptions. A command issued after
`end.at`, when the attempt has already ended, has no entry. In an attempt that ends with detail
"mismatch", the last `issue` up to `end.at` has the index of the `cmd` entry in `journalIn` that
its command differs from. S2 checks the rule for every `issue` and `sdkIssue` event up to
`end.at`. It rejects every attempt that ends with "mismatch", and the check `H` ("Why each event
happened", below) checks that the command and the entry really differ.

## Trace events

```
Event =
  | { t: "issue",     fiber: "f0" | "f1" | null, cmdIdx, cmd,
      cause: IssueCause }                         // the executor issued this command (cmd as in
                                                  // Entry); fiber: the fiber it acts for, null
                                                  // for a sample or the executor's own cancel
  | { t: "sdkIssue",  cmdIdx, cmd, signalIdx }          // the SDK issued this command itself (cmd as in
                                                        // Entry; today only cancelCall, by "sdk");
                                                        // signalIdx: the journal index of the cancel
                                                        // entry whose observation made the SDK issue it;
                                                        // emitted live and on replay, as "issue" is
  | { t: "consume",   entryIdx, entry }                 // the race consumed this journal entry (its content)
  | { t: "sample",    cmdIdx, reading, trueTime }       // a sample applied; trueTime is the environment's
  | { t: "deliver",   fiber, op, value, turn: TurnRef }
                                                  // a result reached a fiber
  | { t: "interrupt", fiber, cause: "cancel" | "race" | "timeout" | "closing" | "exit",
      turn: TurnRef }                             // "cancel": a cancel signal's turn interrupts
                                                  // the root (S13); "exit": the root's exit
                                                  // interrupts a non-daemon fiber it forked that
                                                  // is still running, as Effect interrupts
                                                  // forked children (M15), whatever ended the
                                                  // root; "timeout": no statement produces it
                                                  // (H5); fiber names the fiber interrupted
  | { t: "abort",     op, cause: "interrupt" | "deadline" | "ended" }  // the executor aborted a run's signal
  | { t: "clock",     fiber, L }
  | { t: "draw",      fiber, value }
  | { t: "violation", kind: "blocked" | "refusedAtClosing" | "foreign" | "overflow" | "other" }
  | { t: "freeze" }                                     // a retryable failure is held
  | { t: "warn",      which: 1 | 2, runs: OpName[], tick }
  | { t: "rootExit",  outcome: Outcome }
  | { t: "turn",      cause: "journal" | "local" | "first",
      entryIdx?: number }                 // for "journal": the journal index of its cause
  | { t: "release",   fiber, op, cause: "interrupt" | "race" | "exit",
      turn: TurnRef }                             // a fiber stopped awaiting or owning an
                                                  // operation
  // closure lifecycle, one per run, in trace order (samples included, op "sample:<cmdIdx>"):
  | { t: "wrapper", op, cmdIdx }        // the SDK asked the executor's wrapper for the closure
  | { t: "enter",   op, cmdIdx }        // the wrapper called the closure (an execution)
  | { t: "refuse",  op, cmdIdx }        // the wrapper refused it (terminal abort)
  | { t: "done",    op, cmdIdx, outcome: "ok" | "terminal" | "retryable" | "aborted" }
                                        // the closure itself completed (emitted by the environment)
  | { t: "settle",  op, cmdIdx, outcome: "ok" | "terminal" | "retryable" | "aborted" }
                                        // the executor learned of the completion
  | { t: "propose", op, cmdIdx, outcome: "ok" | "terminal" | "retryable" }
                                        // the executor returned the outcome to the SDK

TurnRef =                                         // the turn an event belongs to
  | number                                        // a "journal" turn: the entryIdx of its cause
  | "first"                                       // the first turn
  | "local"                                       // a "local" turn: says only that the event is
                                                  // in a local turn's work

IssueCause =
  | { by: "fiber",    turn: TurnRef }             // handler code in `fiber` started a durable
                                                  // operation
  | { by: "deadline", run: number }               // the deadline sleep of the run issued as
                                                  // command `run` (§7.3); fiber: the run's fiber
  | { by: "sample",   turn: TurnRef }             // the turn's own clock sample (§4); fiber null
  | { by: "release",  turn: TurnRef }             // the executor's cancel of a call whose id had
                                                  // arrived, owed when its fiber released it (§3)
    | { by: "id",       entryIdx: number }          // owed because the race consumed invocation
                                                  // id entry entryIdx (§3, M3, M10)
  | { by: "link",     prev: number }              // the next link of a sleep longer than 2 ms,
                                                  // issued when the previous link, command
                                                  // `prev`, completed; fiber: the sleep's owner
```

`fiber` is the fiber id. Ticks are integers; the environment advances them.

## Why each event happened

The fields `cause` on `issue` and `turn` on `issue`, `deliver`, `interrupt` and `release`
record why the executor did something. Each is determined by the event's position in the trace
together with the journal and the program: the fields add no information. They state the
model's derivation, and the check `H` derives the same thing independently by the rules below,
from the journal, the program and events that carry no new field, and fails on any difference.
A model that cannot give an event one of these causes has found a gap in this file: it reports
it and does not invent a cause.

Terms:

- Operation. A run, sleep, call or send whose op is an OpName of the program, the attach of a
  send counted as the send's operation. A clock sample and a deadline sleep are not operations:
  the rules below about owners, releases and deliveries do not apply to them.
- A turn's work. A "first" or "journal" turn's work begins at the `sample` event that applies
  the sample the turn issued; a "local" turn's at its `turn` event. It ends at the first later
  `consume` or `turn` event, or at the attempt's end. A turn whose sample is never applied has
  no work. Fibers run only in a turn's work, and the race is awaited only outside it (§3, §4:
  a turn's cause is delivered only after its sample is applied).
- Foreign resumes are out of scope. The step 7 specification excludes them, and the bounded
  checker has no input that produces one (S5 is excluded there). `H` rejects every
  `violation` of kind `foreign`, so no rule below has to say what happens after one. If a
  later tier adds foreign resumes, this file is revised first.
- Closing. Closing is latched at `rootExit` or at the attempt's first `violation`, whichever
  comes first (X6.1): from then on no result is delivered, no durable start is allowed and no
  turn is taken from the cause queue. The rest of the latching turn's work still runs, and it
  can hold other fibers' events, such as a daemon's `clock`, `draw` or refused start. Closing's
  own steps begin later, with a `turn` event of cause "local" (§3: a local cause is "a foreign
  resume or interruption reaching the guard, or a closing step"). In that turn's work closing
  interrupts, with cause `closing`, every fiber that has not ended: after `rootExit` only
  daemons remain; after a violation any fiber may. Closing has exactly one local turn, and it
  is the only `turn local` in an attempt. Its later work, such as a cancel owed when an id
  arrives during closing, lies outside every turn.
- Sleep links. A `sleep` whose `ms` is more than 2 is issued as links of at most 2 ms that add
  up to its `ms` (3 is issued as 2, then 1). The first link is the sleep's `{ by: "fiber" }`
  issue. The completion of a link before the last gets a journal turn that delivers nothing;
  in that turn's work the next link is issued with cause `{ by: "link", prev }`, where `prev`
  is the cmdIdx of the link that completed. The last link's completion is the sleep's result.
  Each link is a command of the same operation.
- Journal turns. A journal turn's cause entry is a `cancel` entry or a `notif` of an
  operation's command whose value is not an `invocationId` and that is not a retained run's
  result. A retained run is a run its owner released, with any cause, before its result was
  consumed (§3, M15). A sample's result, a deadline sleep's completion and a retained run's
  result get no turn (C21). No "first" or "journal" turn begins once closing is latched (X6.1,
  C30, §8).
- Ends. The attempt ends at its `End`, of any kind: `output`, `suspended`, `ended`, `crashed`,
  `killed` or `retry`, a mismatch included. An end with detail "mismatch" is one only if the
  attempt's last `issue` has a cmdIdx below the length of `journalIn` and a `cmd` different
  from the command entry there (`End` above: "a replay that issued a different command"); `H`
  checks this. The attempt is frozen in some stretch of the trace
  if a `freeze` event lies in it.
- Stops. The attempt stops at a point if, there, it ends with a kind other than `output` or
  `suspended` (an end with detail "mismatch" counts, whatever its kind), or a `freeze` event
  comes. No correct history ends `output` or `suspended` with an obligation still due:
  Output is written only after closing's own work, and the executor finishes a turn's work,
  and issues any command an id owes, before it awaits the race again, which is the only place
  the SDK can suspend.
- Obligations inside a turn. A rule below that requires an event later in a turn's work, after
  some earlier event of that work, is met if the attempt stops (above) in that work, or at its
  end, before the required event. This covers the owed `{ by: "release" }` cancel, the
  deadline sleep after its run, the same-turn release rule, the release of a race's loser, the
  delivery of a journal turn's entry, and K1's interrupt. A mismatch attempt whose last issue is
  a run with a deadline ends before the deadline sleep, so it is covered.
- Interrupted. A fiber is interrupted by an `interrupt` event with cause `cancel`, `exit` or
  `closing`. An `interrupt` with cause `race` only marks a race loss: it releases the loser
  alone, with cause `race`, and never counts as the fiber being interrupted.
- Owner. The owner of an operation is the fiber of the `{ by: "fiber" }` issue that issued it
  in this attempt (§3: "The executor records one awaiting fiber per operation: the fiber that
  started it"). The owner of an attach is the owner of its send. This file reads §3's
  "operations a live fiber is awaiting" as the operations a fiber holds, by that sentence: a
  result is delivered to its holder wherever the holder is suspended. A fiber holds an operation it
  owns from its issue until the operation is delivered to it or it releases it.
- Releases. When an interruption takes effect in a fiber, it releases, with cause "interrupt",
  the operations of the `await` or `race` statement it is suspended at when the interruption
  takes effect. An interruption raised inside an `uninterruptible` body or an `ensuring`
  finalizer takes effect where the outermost `uninterruptible` body or `ensuring` finalizer
  around it ends, where the fiber is suspended at no statement: it releases nothing with cause
  "interrupt", skips the rest of its body, runs the finalizers of every `ensuring` whose body
  (not finalizer) contains that point, innermost first, and then releases everything it still holds with
  cause "exit". When a fiber reaches a
  `race` whose winner has been delivered to it (in this turn or an earlier one) and whose loser
  it still holds, the history shows, in the turn's work where it reaches the race, one
  `interrupt` of that fiber with cause "race" and then the release of the loser with cause
  "race". If both operations were delivered before the fiber reached the race, there is
  neither. When a fiber's body ends, its finalizers included, it releases every
  operation it still holds with cause "exit": the operations it started and never awaited
  (M15). The root's body ends before its exit is reported, because
  Effect interrupts the root's children and waits for them first (§5), so the root's "exit"
  releases can come in an earlier turn than `rootExit`. A cancel can be consumed in that
  interval, and its turn is K1 (C30 absorbs a cancel only once the root's exit has been
  reported). K1 then interrupts nothing: the root's body has ended, so its result is fixed, as
  in Effect, and the invocation reports the root's own outcome (C30, F16; the owner's ruling
  of 2026-12-12). The history shows that the body has ended by an `exit` interrupt of a child
  before K1, which the root's body end always gives when the root still has a running child.
- K1. The first turn in the attempt whose cause is a `cancel` entry.
- Compensation. A `send` issued by handler code of any fiber, daemon fibers included, in K1's
  work or a later turn's (§5: "'After the first cancellation' below means from that turn on").
  A send issued before K1 (after a cancel signal was consumed, C29) is not a compensation; the
  executor cancels it as it would a call (S15). A plain `call` is never a compensation.
- Completed. A call or send is completed at a point if, before that point in this attempt, the
  race consumed its result: a non-id `notif` of the call, or of the send's attach. A send
  itself has no result other than its id.
- Recorded. A call's or send's id is recorded at a point if the race consumed the first
  `notif` whose value is `{ invocationId }` for it before that point, and no `freeze` event
  came before that consume in this attempt (C18, M11: an entry consumed during the freeze is
  left for the next attempt).

What the executor owes, by §3:

- When the race consumes the first id of call or send c, with c's owner F, outside the freeze:
    - if c is a send that F still holds, and closing has not been latched: the attach
    `{ c: "attach", op, target: key }`, with c's op and key, fiber F (M3);
  - else if F released c, c has not completed, and c is a call or a send that is not a
    compensation: `{ c: "cancelCall", target: c, by: "executor" }`, fiber null;
  - otherwise nothing (M10, C27; a call that has completed is not cancelled; an id that
    arrives once closing is latched, for a send whose fiber still holds it, owes nothing, by
    S11).
  The owed command is the next trace event after that `consume`, apart from `done` events, and
  has cause `{ by: "id", entryIdx }`. Only the attempt stopping (Terms) directly after the
  `consume`, again apart from `done` events, excuses its absence.
- When F releases call or send c whose id is recorded, c has not completed, and c is not a
  compensation: the same cancelCall, fiber null, with cause `{ by: "release", turn }`, where
  `turn` is the release's turn, issued after the release and within the same turn's work
  (§3, §5, §8: closing cancels the calls of the fibers it interrupts). Other events, other
  releases and their cancels included, may come between the release and its cancel.
- At an `output` end: every call, and every send that is not a compensation, that its owner
  released in the attempt and that has not completed has its id recorded and an executor
  cancelCall for it issued in the attempt (S15, S23, §7.7).
- Interim, until the owner rules on fibers blocked at closing: no cancel is owed for a call or send that
  a daemon still holds at closing because an `uninterruptible` region or an `ensuring`
  finalizer keeps it from releasing it. This departs from C13's literal text ("Closing cancels
  the calls of the fibers it interrupts") and from S23's "and its calls cancelled". A model that
  cancels such a call fails H3.
- Nothing else. The SDK's own cancels are `sdkIssue` events and are a separate mechanism (A3);
  they neither owe nor replace the executor's.

What each field must agree with. Each rule ends with what `H` compares the field against.

- H0, shape. `H` checks this rule first. Every field whose values this file lists, such as a
  cause or an event type, has one of those values. Every fiber that an event refers to is
  declared in the program. Every OpName in the program matches /^[a-z][a-z0-9]*$/ and is not
  the name of a property of `Object.prototype`; `constructor` is the only such property name
  that the pattern allows. `H` rejects a history that breaks H0 with an H0 message, and checks
  the later rules only on histories that pass H0.
  `H`'s monitor reads the history as the stream that "The event stream" describes, and decodes
  each item as it arrives. It rejects these items with an H0 message: an item that is not an
  object; an item whose `s` is not a string, or is not one of the stream's five kinds,
  including a property name of `Object.prototype` such as `constructor`; an item out of the
  stream's order; any item after `invocationEnd`; and an item with a field that the line for
  the item's kind in "The event stream" does not show.
  Compared against: the lists in this file, the program's fibers and operation names, and, for
  the monitor, the stream's kinds and order.
- H1, placement. Every `deliver`, `interrupt` and `release`, and every `issue` whose cause is
  `fiber` or `release`, lies within the work of the turn it names. A `{ by: "deadline" }` issue
  is the first `issue` after the issue of its run, in the same turn's work, with the run's
  fiber (§7.3). A `{ by: "sample" }` issue lies between its turn's `turn` event and the
  `sample` event that names its cmdIdx, or the attempt's end if there is none. In a "first" or
  "journal" turn, the first `issue` after its `turn` event is its sample, unless the attempt
  stops (Terms) before any `issue`; such a turn issues no other sample, and a "local" turn
  issues none (C14, C19). Every `clock`, `draw` and `rootExit`, and every `abort` with cause
  `interrupt`, lies within the work of some turn, and closing's local turn counts as one:
  handler code runs only there, and these events have no `turn` field to name one. Every
  journal turn's cause entry is as Terms, "Journal turns", says, and no first or journal turn
  begins once closing is latched (Terms, "Closing"). An attempt that ends `output` has
  closing's `turn local`, after its `rootExit` or its first `violation`. A `{ by: "link" }`
  issue lies in the work of the journal turn whose entry is the completion of command `prev`.
  No `violation` of kind `foreign` occurs (Terms).
  Compared against: the `turn`, `sample` and `consume` events, the journal, `rootExit` and the
  attempt's end.
- H2, who issued it. A `{ by: "fiber" }` issue has a fiber that is not null, and its command
  matches a statement with the same op in that fiber's body. The statements searched include
  those inside an `uninterruptible` body and those inside both the body and the finalizer of an
  `ensuring`. The command is `run` for a run, `sleep` with the statement's `ms` for a sleep
  (with the first link's `ms` if the sleep is linked), `call` or `send` for a call. Each
  statement's command is issued at most once per attempt. A `{ by: "link" }` issue is a `sleep`
  of the same op and fiber as command `prev`, with the next link's `ms` (Terms, "Sleep links").
  A `{ by: "deadline" }` issue is `{ c: "sleep", op: "deadline" }`. Its `ms` equals the run
  statement's `deadline` (confirmed in de-19), and its `run` names the issue of a run whose
  statement declares a deadline. Each such run that is issued has exactly one deadline issue,
  subject to Terms' "Obligations inside a turn"; a run refused before it is issued, such as one
  whose deadline is at least the inactivity limit, has neither an issue nor a deadline issue. A
  `{ by: "sample" }` issue is `{ c: "run", op: "sample" }` with fiber null. No cause `fiber`
  issues an attach or a cancelCall. Compared against: the program text.
- H3, owed and only owed. Each `{ by: "id" }` or `{ by: "release" }` issue is a command owed
  under "What the executor owes" above, issued at the place and with the fiber that its item
  there states. Every command owed is issued once, including those of that list's "At an
  `output` end" item. Every executor cancelCall and every attach has one of these two causes.
  An `{ by: "id" }` issue's entryIdx names a consumed `notif` with an `invocationId` value, of
  a `call` or `send` issued in this attempt, and is the first such `notif` for that command. No
  `notif` whose `of` names a `send` has a value other than an `invocationId`. In a mismatch
  attempt `H` checks the last issue's own `cmd` as it checks any other issue's. Compared
  against: the journal's id entries, result entries and command contents (op and key), the
  order of `consume` events, `release` events (which must satisfy H4), K1 and `rootExit`. `H`
  computes what is owed on its own and requires equality in both directions, so a missing
  attach fails, and so does an extra one.
- H4, releases. A `release` names an operation, and the fiber that holds that operation. An
  operation is released at most once per attempt, and never after it was delivered.
  - Cause `race`: a `race` statement in the fiber's body names this operation and one other,
    and the fiber was delivered that other operation earlier in the attempt.
  - Cause `interrupt`: the fiber was interrupted (Terms: cause `cancel`, `exit` or `closing`)
    earlier in the attempt, and the fiber's body has an `await` or `race` statement that names
    the operation and lies outside every `uninterruptible` body and every `ensuring` finalizer,
    nested ones included. An interruption takes effect only where the fiber is interruptible.
    Effect runs regions and finalizers uninterruptibly, and a release with cause `interrupt`
    covers only the operations of the statement the fiber is suspended at (Terms, "Releases").
  - Cause `exit`: after the release, the attempt has no `deliver`, `interrupt`, `release`,
    `issue`, `clock` or `draw` whose `fiber` field names that fiber, except other `exit`
    releases. An `issue` names the fiber through its `fiber` field, so the issue of a deadline
    sleep belongs to the fiber of its run. For what an `output` end needs, see H1.
  - When a fiber whose body has neither an `uninterruptible` nor an `ensuring` is interrupted
    (Terms), every operation it holds is released in the same turn's work: the ones it was
    suspended at with cause `interrupt`, the rest with cause `exit`.
  - At an `output` end with no `violation`, every operation owned by the root or by a
    non-daemon fiber has been delivered or released. Daemon fibers are exempt (S6), and closing
    may end with a daemon still blocked; what closing must do for such a daemon is an open
    question for the project's owner. If a fiber is still blocked in a region at closing, the
    Output is a Defect with detail "live", even when `rootExit` reported success. `H` does not
    check that detail: a history has no event for a fiber entering or leaving a region, so `H`
    cannot tell that a fiber is blocked in one.
  Compared against: the owner, from `issue`; earlier `interrupt` and `deliver` events; the
  program's `race`, `uninterruptible` and `ensuring` statements and its `daemon` flags; K1;
  `rootExit`; the end kind.
- H5, interrupt causes. Each interrupt must satisfy the item for its cause.
  - `cancel`: the root, in K1's work; at most one in an attempt; never after an `exit`
    interrupt in the attempt (Terms, "Releases").
  - `exit`: a non-root, non-daemon fiber, at most once per attempt. The root's body has ended
    by then, so after the interrupt no event of the root (`fiber` field "f0") follows, other
    than a `release` with cause `exit`. `rootExit`, events whose `fiber` is null (such as the
    cancels owed by the root's releases) and events with no `fiber` field (such as `abort`
    events of the root's runs) do not count.
  - `closing`: a fiber that has not ended, in the work of closing's local turn: a daemon, or,
    when a violation latched closing, any fiber. Every fiber that holds an operation at
    closing's `turn` event is interrupted with cause `closing`, once, subject to Terms'
    "Obligations inside a turn" and to the attempt stopping (Terms) before closing's `turn`
    event (C13, S23: every live fiber is interrupted at closing). A fiber that already has its
    `exit` interrupt gets no `closing` interrupt. For the events that may follow its `exit`
    interrupt, see the `exit` item above.
  - `race`: earlier in the attempt, the interrupted fiber was delivered an operation of one of
    its `race` statements, and later in the same turn's work as the interrupt it releases the
    other with cause `race`. Within a turn's work, a fiber's `race` interrupts and its `race`
    releases alternate, an interrupt comes first, and each interrupt is followed by one
    release, so two races settled in one turn's work give two pairs (Terms, "Releases").
  - `timeout`: never. The program grammar has no statement with this cause; a timeout around a
    call is written as a `race`.
  Compared against: K1, from the `turn` events and the journal; the program's `daemon` flags
  and `race` statements; `rootExit`; closing's `turn` event; the root's later events; which
  operations each fiber holds at closing's `turn` event, from `issue`, `deliver` and `release`
  events (H4).
- H6, deliveries. A `deliver` lies in a "journal" turn N, has entry N's value, names the
  operation of the command entry N belongs to (the send's op for an attach's result), and names
  that operation's holder. A turn has at most one `deliver` (S4). A journal turn whose entry is
  a non-id `notif` has a `deliver` of that entry once its sample is applied, unless the entry
  completes a sleep link that is not its sleep's last link (Terms, "Sleep links"), subject to
  Terms' "Obligations inside a turn" (M1: a result whose fiber stopped awaiting it gets no
  turn). When the event that latches closing comes in the turn's work before the point where
  its `deliver` would come, that turn has no `deliver`, since no result is delivered once
  closing is latched (Terms, "Closing"). A turn whose entry is a `cancel` has no `deliver`.
  Closing's refused start (§8, C8): handler code may not start a durable operation during
  closing. The history has a `violation` of kind `refusedAtClosing`, either in closing's work
  or in the latching turn's work after closing was latched, with no `issue` for that statement
  and no `deliver` of the defect that the refusal raises. The `violation` has no fiber or
  operation field, so `H` checks only its position and cannot tell which statement was refused.
  Compared against: entry N's value and `of` in the journal; the owner; for a refused start,
  the `violation` event, the latch and the attempt's `issue` events.
- H7, order. No `issue`, `release` or `deliver` names an operation whose first `issue` comes
  later in the attempt. Compared against: trace order.

## Effects

```
Effect = { op: OpName, attempt: number, entered: boolean | null, signalAbortedAtEntry: boolean,
           settled: "ok" | "terminal" | "retryable" | "aborted" | null }
```

One entry is appended each time the SDK asks for a run's closure. `entered` is false when the
executor's wrapper refused to call the closure, and null when the wrapper was still holding it
(at the entry gate or in the freeze) when the attempt ended. An `entered` entry is one execution of the
external effect.

## Children

```
Child = { key: string | null, viaCmd: number, attempt: number, kind: "call" | "send",
          ran: number, cancelled: boolean, killed: boolean }
```

`ran` counts executions of the child's body across all attempts of the parent.

## The event stream (for monitors)

A monitor reads one invocation as a stream of events, in this order, and never sees the whole
history at once:

```
{ s: "program", program }
for each attempt:
  { s: "attemptStart", n, journalIn }
  each trace event, in order, as { s: "event", event }
  { s: "attemptEnd", end, journalOut, effects }
{ s: "invocationEnd", outcome, children }
```

`model.mjs` exports `streamOf(state)`: the stream of everything that has happened up to `state`, so
the enumerator can feed a monitor the new items after each step. Each monitor is
`{ id, init(): M, step(M, item): M, verdict(M): null | { msg, detail } }` with `M` plain JSON, so
that two monitor states can be compared by their serialization.
