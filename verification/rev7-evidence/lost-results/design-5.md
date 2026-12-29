# Design, version 5: a run that finished but whose outcome cannot be saved (#70; conflicts 23 and 24)

Earlier versions: design.md (review/), design-2.md (review-2/, rejected), design-3.md (review-3/, text rejected, shape kept),
design-4.md (review-4/, approved with fixes N1 to N8, applied here).
Owner decisions, 2026-12-27: recovery is an option of the run itself; without it, a lost result stops the handler and the
invocation pauses; the root's exit waits for started recoveries; the two limits marked OWNER below are accepted. INVENTION under rule 5
of the evidence standard; AWS Step Functions' States.DataLimitExceeded is a near match only (a named error that the
catch-all does not catch; it does not say the work ran). Fallback: option C of the owner's choice, a separate recovery
function with review 2's repairs. Versions: effect 4.1.5, SDK 1.18.4, restate-server 1.8.1. Terms: revision 6
(rules.md) as changed by #116, #118, #119; "violation" and closing as in revision 5, rule 7 (#1 comment 7083405609).

## API

`run(name, action, { success, error, onResultLost? })`. `onResultLost: (lost) => Effect<A2, E2, R2>`. The run's type is
then `Effect<A | A2, E | E2, R2 | …>`. `lost` has the run's name, whether the closure succeeded or failed with a declared
error, and a reason from a closed list. It never has the value or an encoder's message.

## A. What the wrapper gives the SDK

A1. When the closure settles, the wrapper classifies its end by the first rule that applies: an abort (§7.5); a cause
    with any other defect or interruption, or the SDK's PauseError or CancelledError, is retryable; an
    undeclared TerminalError, typed or thrown, when it is the cause's only reason (OWNER, 2026-12-27: final, as in
    plain Restate; CancelledError excluded); a declared failure (an Effect action's typed failure, when an error Schema is given and
    the cause holds nothing else; a raw-promise action has none); a success. Anything else is retryable.
A2. A success and a declared failure are journaled as a SUCCESSFUL completion holding an envelope the executor writes:
    {ok: value}, {err: error} or {lost: info}. The executor encodes with `Schema.toCodecJson`, synchronously, after the
    closure settled and outside the abort signal, measures the envelope's bytes, and gives the SDK exactly those bytes
    through a serde that returns them unchanged. On replay only the envelope says which case it was.
A3. The envelope is {lost} if any step after the closure settled throws (encoding, decoding, comparing, measuring), if the
    decoded value differs from the closure's, or if the bytes exceed the configured bound (at or below the server's message
    limit). The comparison is the Schema's derived equivalence with its union case replaced: at a union, EVERY member that
    accepts the closure's value must accept the decoded value and find them equal. It applies inside every container, Set
    and Map included. Properties that no member declares are dropped without a {lost}, as #64 allows.
A4. The executor builds every terminal failure it gives the SDK from an undeclared TerminalError or an abort: a code in
    range, a message cut to a fixed length, string metadata within a fixed size. A retryable failure's message, code and
    metadata get the same limits, since the SDK copies them into a terminal failure when retries run out.
    Building it never throws: if reading a message, code or metadata throws, a fixed failure is used instead.
A5. The wrapper logs an error for {lost} BEFORE it proposes the record. A logger that throws is ignored. A recovery that
    fails is logged too, whether or not anything awaits it.
A6. When the endpoint is built, both Schemas are checked and refused with a message that names the part at fault:
    a. a codec that is asynchronous or needs services;
    b. a union whose members can overlap, in encoded OR in decoded form. Nested unions are flattened first. Two members are
       separate if their types differ (string, number, boolean, null, array, object), if their sets of literals do not
       overlap, or if they are objects sharing a required key whose sets of literals do not overlap. A union that cannot
       be shown separate this way is refused, with advice to add a tag;
    c. #64's sampled round trip, with a fixed seed and a stated sample count, so the same Schema always gets the same answer.
       It uses A3's comparison.

## B. What the handler sees

B1. The turn that takes a {lost} record from the head of the cause queue, whose fiber still awaits it, does one of these:
    a. no onResultLost: the executor records a violation naming the run. Nothing is delivered. The attempt closes and its
       outcome is a defect, so Restate retries and then pauses (#118). Every replay does the same at the same turn.
    b. onResultLost given: the awaiting fiber goes on with onResultLost(lost), and its exit is the run's exit. One
       uninterruptible region covers both the end of the await and the whole recovery; only the await itself can be
       interrupted. Its own steps are ordinary runs and calls, under these same rules. A recovery that marks part of
       itself `Effect.interruptible` gives up the guarantee for that part.
B2. A {lost} record whose fiber no longer awaits it is dropped at the head, as every other result is (M1). So is one still
    queued when closing starts. A5 logged both.
B3. Closing after the violation in B1a differs from rule 7 and §8 as follows. From the violation:
    - the executor issues no command, so C13's cancels of calls are not issued;
    - it aborts no run's signal because of the closing or a deadline, and journals no refusal. Restate's abort timeout
      still aborts executing runs (C7), and S16(d) then applies. The entry gate lets no further closure start;
    - it waits, on the closures themselves and not through the race, for closures already entered to settle. It gives the
      SDK their successes, declared failures, {lost} envelopes and terminal failures first. Then it gives the SDK, in issue order, the
      retryable failures of runs that have a retry limit, so that the limit still counts them, and discards the others;
    - it ends the attempt, with a retryable error naming the run whose result was lost, only after the SDK has proposed
      every one of those outcomes: at the earliest one event-loop turn after the last wrapper returned. If the VM ends the
      attempt first on a retryable failure, the next attempt names the lost run.
    A lost record that is queued during a freeze waits until the freeze ends (#119). If the freeze ends the attempt, the
    next attempt takes the record.
B4. A fiber shared by several waiters runs onResultLost once, because the recovery is part of the run, not of the wait.
B5. While any recovery has started and not ended, the root's exit is held: the exit does not start closing, the attempt stays open,
    every fiber goes on as before, and results are delivered as usual. A cancel consumed meanwhile is absorbed (C30). When
    the last recovery ends, closing begins and the outcome is decided from the root's exit as usual. S6 applies during
    the hold as if the root had not exited, so a recovery that nothing can wake is a violation. A violation closes at once.
B6. Calls made by a recovery follow the rules of the place they run in: a timeout inside it cancels its call, as in any
    other code, and after a cancellation C27 applies.

## Claims

| # | Claim | Backing so far |
|---|---|---|
| P1 | Once a closure has settled with a success, a declared failure or an undeclared terminal failure, the form of that outcome never causes another execution of that run command | Argument; the live faults in review/ |
| P2 | A fiber never receives a value that lost a declared field or differs from the closure's by the Schema member that accepted it | Argument; review 3 ran the per-member check on one failing example |
| P3 | A {lost} envelope comes only from the wrapper | Argument from A2 |
| P4 | If a lost result is taken while its fiber waits, then its onResultLost starts, or the invocation does not complete | review-3/oracle3.mjs: 0 violations in 5,149,229 histories of version 3's rules |
| P5 | onResultLost starts at most once per run command in one attempt. Once started, it ends, or the invocation does not complete. Only another run's violation, the attempt's end, or its own interruptible part can cut it short | At most once: the same oracle. The rest: argument from B3, B5 |
| P6 | After the violation no command is issued and no closure is entered, so `sandbox` then `retry` executes the closure once | Argument; review-3/live retryGate for the gate |
| P7 | After a pause under B1a, code whose only change is onResultLost on that run, with the same #66 fingerprint, resumed on the new deployment, replays without a mismatch, and siblings that settled keep their outcomes and do not run again | review-3/live ackWait: charge 1, ship 1, refund 1 |
| P8 | Every {lost} record in the journal was logged at least once | Argument from A5's order |
| P9 | A result that would have been saved correctly is not reported lost | Argument; known exception: an Unknown field whose object was hashed and then mutated |

## Restrictions

| Restriction | Why accepted | Challenge |
|---|---|---|
| Under B1a, earlier holds are not released before the pause | The owner accepted it; the journal stays short, which P7 needs | A hold expires at the bank meanwhile |
| onResultLost does not get the value | It was never saved | A refund that needs the charge id must use a key made before the charge |
| A lost result nobody awaits is only logged, and so is one still queued when closing starts, even with onResultLost | A good result is dropped there too | Both charges in Effect.all are lost: A recovers and then fails, which interrupts B |
| A crash before the server stores the envelope repeats the closure | S16(d), (e) | A payment run must be idempotent anyway |
| OWNER: another run's lost result, with no onResultLost, stops a recovery in progress and pauses | It is visible, and the fix is to add the option to that run too | all([charge with recovery, ship without]) both lost |
| OWNER: a cancel cannot end a pause under B1a; new code or a kill can | The lost record comes before the cancel in the journal | An operator cancels and sees it pause again |
| A recovery that never ends holds the root's exit, and cancellation, until a kill | The owner accepted it, as in #117 | A refund service that is down for a day |
| While the root's exit is held, other background fibers go on: one may start a new charge, or pause the invocation by losing a result | Stopping only some fibers would need a second kind of closing | A daemon that loops |
| Untagged overlapping unions are refused, with some safe ones: Literals or String, templates, tuples told apart by an element, optional tags, NullOr(Unknown) | They can drop a field silently, and the rule must be decidable | An existing API type without a tag |
| #1 says a declared run failure is a TerminalError with metadata | Must be amended for runs; calls keep it | A dashboard that reads the metadata |
| #70 asks that compensation registered on success runs | It does not; onResultLost replaces it | acquireRelease(charge, refund) without the option |
| Restate's UI shows a declared failure and a lost result as a successful run | The envelope says otherwise | An operator filters on failed runs |

## Evidence planned

Rule 1, live, failing control in brackets: oversized success and declared error [raw value to the SDK]; undeclared
TerminalError with a 2 MiB message and with numeric metadata [passed through]; NaN and toFixed(2) [build check alone]; the
three overlapping unions of review 3 [union equivalence alone]; errors that imitate a lost record [version 1's reserved
key]; race, unjoined fork, catchCause and sandbox-retry without the option pause after one execution [deliver a defect]; a
recovery under a cancel, and in a detached fiber when the root exits, refunds once [unmasked; exit not held]; P7 beside a
running sibling run and a sibling call [apply C13; abort siblings; open gate; no wait; end the attempt 10 microtasks
after settlement; discard a limited run's failure]; a recovery nothing can wake [S6 off during the hold]. Register entries with probes: race
children do not inherit the uninterruptible mask; outcomes proposed just before an error ends the attempt are stored; resume
onto another deployment. Rule 2: grammar and bounds published first, covering detached fibers, races inside a recovery,
sibling calls, two lost runs, the freeze and its end, cancels, crashes, and P7 as two programs over one journal. Rule 3:
proofs of P1 to P7 and P9's classification for the executor's model.
