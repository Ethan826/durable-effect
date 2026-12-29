# Design, version 2: a run that finished but whose outcome cannot be saved (#70; conflicts 23 and 24)

Version 1 is design.md; its review's scripts and output are in review/. Owner decisions, 2026-12-27: a lost result is
a named defect; a lost result that reached a fiber must be acknowledged, or the invocation pauses. This text is an
INVENTION under rule 5 of the evidence standard. AWS Step Functions' States.DataLimitExceeded is a near match only
(a named error that the catch-all does not catch; it says nothing about work having run). Versions: effect 4.1.5,
SDK 1.18.4, restate-server 1.8.1. Terms: revision 6 (rules.md), as changed by #116, #118, #119.

## A. What the wrapper gives the SDK

A1. The wrapper classifies the closure's end once: success, declared failure, undeclared terminal failure (the
    author threw a TerminalError), abort (§7.5), or retryable failure. A retryable failure and an abort keep
    revision 6's rules, with A5's limits on message, code and metadata.
A2. For a success, the executor encodes the value to bytes with the success Schema, synchronously, after the
    closure has settled and outside the run's abort signal. It decodes those same bytes and compares the result
    with the closure's value by the Schema's derived equivalence. A `void` run has a fixed one-value encoding.
A3. For a declared failure, the same with the error Schema. With no error Schema, no failure is declared.
A4. The outcome is LOST if encoding or decoding throws, the comparison fails, or the bytes exceed the configured
    bound. Otherwise the SDK gets exactly those bytes, through a serde that returns them unchanged.
A5. The executor itself builds every terminal failure the SDK receives: a whole-number code in range, a message cut
    to a fixed length, and metadata with string values only, within a fixed total size. It drops the reserved key from
    any metadata an author supplied, on TerminalError and RetryableError alike.
A6. A LOST record is a terminal failure with the reserved key and: the run's name (cut to a fixed length), whether the
    closure succeeded, failed with a declared error, and a reason code from a closed list. No encoder message.
A7. A LOST record is a settled terminal outcome under M2 and #119: during a freeze it goes to the SDK before any
    retryable failure.

## B. What the handler sees

B1. The reserved key counts only on a run's completion. On a call's failure or anywhere else it is ordinary metadata.
B2. When a LOST record is consumed and its fiber still awaits it, the fiber receives a defect of an exported, tagged
    class with the record's fields, and the executor adds the run to the attempt's UNACKNOWLEDGED set.
B3. When no fiber awaits it, it is delivered to no fiber and only logged as an error (first consumption, live only).
B4. `recoverLostResult(effect, f)` runs `effect`. If it ends with a cause holding lost-result defects, it runs `f` with
    all of them. When `f` succeeds, the executor removes exactly those runs from the set. If `f` fails, they stay in
    it. A cause that also holds other defects or an interruption is not recovered.
B5. When the root exits, whatever its exit, a non-empty set makes the outcome a defect naming the runs. Restate then
    retries and pauses (#118). The set is rebuilt from the journal by replay; it is not journaled itself.
B6. Catching the defect by any other means (catchDefect, sandbox, race, exit) does not empty the set.

## Claims

| # | Claim | Backing so far |
|---|---|---|
| N1 | Once a closure has settled with a success, a declared failure or an undeclared terminal failure, the form of that outcome never causes another execution of that run command | Argument; live runs of version 1's shapes in review/ show the faults, and that a small string record runs once |
| N2 | A fiber never receives a value that differs from the closure's (by the Schema's equivalence) | Argument |
| N3 | Only the executor can produce a LOST outcome | Argument from A5 and B1 |
| N4 | If a LOST record reached a fiber and was not acknowledged, the invocation never completes with a success, a declared failure or a cancellation | Argument from B5 |
| N5 | Acknowledged or not, every attempt over the same journal computes the same set at the same point | Argument from S1 and S2 |
| N6 | A result that would have been saved correctly is never reported LOST | Argument; the equivalence may be too strict |

Accepted limits: a crash before the server acknowledges the record still repeats the closure (S16(d), (e)). Code that
turns the defect into an ordinary failure and retries issues a NEW run command and repeats the effect (sandbox then
retry: 4 charges), though the invocation then pauses. After a pause, resume and cancel pause again; kill ends it with no
compensation; new code that acknowledges works only if no later step was journaled. The value itself cannot be recovered.

## Evidence planned (standard, comment 7140679186)

Rule 1, live, each with a failing control: oversized result; oversized declared error; undeclared TerminalError with a
2 MiB message and with numeric metadata; the three forgeries; NaN and toFixed(2); race, unjoined fork, catchCause and
sandbox then retry end paused; recoverLostResult refunds once and completes. Rule 2: bounded search over endings, crashes,
cancels, the freeze and acknowledgement. Rule 3: proofs of N1, N3, N4 and N5 for the executor's model.
