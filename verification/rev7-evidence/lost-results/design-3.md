# Design, version 3: a run that finished but whose outcome cannot be saved (#70; conflicts 23 and 24)

Earlier versions: design.md (review/), design-2.md (review-2/, rejected). Owner decision, 2026-12-27: recovery is an
option of the run itself; without it, a lost result stops the handler and the invocation pauses. INVENTION under rule 5
of the evidence standard; AWS Step Functions' States.DataLimitExceeded is a near match only (a named error that the
catch-all does not catch; it does not say the work ran). Fallback: option C of the owner's choice, a separate recovery
function with review 2's repairs. Versions: effect 4.1.5, SDK 1.18.4, restate-server 1.8.1. Terms: revision 6
(rules.md) as changed by #116, #118, #119; "violation" and closing as in revision 5, rule 7 (#1 comment 7083405609).

## API

`run(name, action, { success, error, onResultLost? })`. `onResultLost: (lost) => Effect<A2, E2, R2>`. The run's type is
then `Effect<A | A2, E | E2, R2 | …>`. `lost` has the run's name, whether the closure succeeded or failed with a declared
error, and a reason from a closed list. It never has the value or an encoder's message.

## A. What the wrapper gives the SDK

A1. When the closure settles, the wrapper classifies its end: success, declared failure (an Effect action's typed
    failure, when an error Schema is given; a raw-promise action has none), undeclared terminal failure (a
    TerminalError), abort (§7.5), or retryable failure.
A2. A success and a declared failure are journaled as a SUCCESSFUL completion holding an envelope the executor writes:
    {ok: value}, {err: error} or {lost: info}. The executor encodes with `Schema.toCodecJson`, synchronously, after the
    closure settled and outside the abort signal, measures the envelope's bytes, and gives the SDK exactly those bytes
    through a serde that returns them unchanged. On replay only the envelope says which case it was.
A3. The envelope is {lost} if encoding or decoding throws, if the decoded value is not equivalent to the closure's by the
    Schema's derived equivalence, or if the bytes exceed the configured bound (at or below the server's message limit).
A4. The executor builds every terminal failure it gives the SDK from an undeclared TerminalError or an abort: a code in
    range, a message cut to a fixed length, string metadata within a fixed size. A retryable failure's message, code and
    metadata get the same limits, since the SDK copies them into a terminal failure when retries run out.
A5. The wrapper logs an error when it writes {lost}, so every lost result is logged at least once.
A6. When the endpoint is built, #64's round-trip check covers both Schemas and refuses a codec that is asynchronous or
    needs services. For every union in a Schema, values generated from EACH member must survive the whole union's round trip
    by that member's own equivalence. That refuses Union([{status}, {status, chargeId}]), which drops chargeId.

## B. What the handler sees

B1. The turn that takes a {lost} record from the head of the cause queue, whose fiber still awaits it, does one of these:
    a. no onResultLost: the executor records a violation naming the run. Nothing is delivered. The attempt closes and its
       outcome is a defect, so Restate retries and then pauses (#118). Every replay does the same at the same turn.
    b. onResultLost given: the awaiting fiber goes on with onResultLost(lost), uninterruptible from the moment of delivery,
       and its exit is the run's exit. Its own steps are ordinary runs and calls, under these same rules.
B2. A {lost} record whose fiber no longer awaits it is dropped at the head, as every other result is (M1). A5 logged it.
B3. After the violation in B1a, the executor issues no command (rule 7), but before it ends the attempt it waits for
    executing closures to settle and gives their outcomes to the SDK, as §7.7 does before Output, so that the retries do
    not execute those closures again.
B4. A fiber shared by several waiters runs onResultLost once, because the recovery is part of the run, not of the wait.

## Claims

| # | Claim | Backing so far |
|---|---|---|
| P1 | Once a closure has settled with anything but a retryable failure or an abort, the form of its outcome never causes another execution of that run command | Argument; the live faults of versions 1 in review/ |
| P2 | A fiber never receives a value not equivalent to the closure's, nor one missing a field its union member declares | Argument; A6 samples |
| P3 | A {lost} envelope comes only from the wrapper | Argument from A2: author errors reach the journal only as failures |
| P4 | If a lost result reaches the head of the queue while its fiber waits, then either its onResultLost runs, or the invocation does not complete | Argument from B1 and rule 7 |
| P5 | onResultLost is started at most once per run command in one attempt, and a cancellation, a losing race or a sibling's failure after delivery does not stop it | Argument; probe3.mjs shows one refund for two joins |
| P6 | Without onResultLost, no command follows the violation, so `sandbox` then `retry` executes the closure once | Argument from rule 7 |
| P7 | After a pause under B1a, new code that differs only by adding onResultLost to that run replays the journal without a mismatch | Argument; review/ fixNoFinalizer, one flag-switched deployment |
| P8 | Every lost result is logged at least once | Argument from A5 |
| P9 | A result that would have been saved correctly is not reported lost | Argument; known exception: an Unknown field whose object was hashed and then mutated |

## Restrictions

| Restriction | Why accepted | Challenge |
|---|---|---|
| Under B1a, earlier holds are not released before the pause | The owner accepted it; the journal stays short, which P7 needs | A hold expires at the bank meanwhile |
| onResultLost does not get the value | It was never saved | A refund that needs the charge id must use a key made before the charge |
| A lost result nobody awaits is only logged | A good result is dropped there too | Both charges in Effect.all are lost: A recovers and then fails, which interrupts B |
| A crash before the server stores the envelope repeats the closure | S16(d), (e) | A payment run must be idempotent anyway |
| #70 asks that compensation registered on success runs | It does not; onResultLost replaces it | acquireRelease(charge, refund) without the option |
| Restate's UI shows a declared failure and a lost result as a successful run | The envelope says otherwise | An operator filters on failed runs |

## Evidence planned

Rule 1, live, control in brackets: oversized success and oversized declared error [raw value to the SDK]; undeclared
TerminalError with 2 MiB message and with numeric metadata [passed through]; NaN and toFixed(2) [build check alone]; an
author's TerminalError and RetryableError imitating a lost record [version 1's reserved key]; race, unjoined fork,
catchCause and sandbox-retry without the option pause after one execution [deliver a defect instead]; onResultLost under a
cancel refunds once [interruptible recovery]; P7 as a second deployment [an executor that lets finalizers journal a step].
A register entry with probes for how Effect resumes a fiber into an uninterruptible continuation. Rule 2: bounded search over
endings, crashes, cancels, races, shared fibers, nesting, the freeze and its end. Rule 3: proofs of P1, P2's classification,
P3, P4, P5 and P6 for the executor's model.
