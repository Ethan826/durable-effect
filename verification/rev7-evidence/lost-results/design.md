# Design: a run that finished but whose outcome cannot be saved (#70; conflicts 23 and 24)

Status: the owner chose this design on 2026-12-27, subject to this adversarial review.
Versions: effect 4.1.5, @restatedev/restate-sdk 1.18.4, restate-server 1.8.1.

## Problem

SDK 1.18.4 serializes a run's result after the closure returns. If that throws, the attempt aborts with
nothing journaled, and the closure runs again (`spike/node_modules/@restatedev/restate-sdk/dist/context_impl.js`,
`doRun`). #64 ran this live with a bigint: 4 executions in 9 s. An oversized message is read in the server
source to do the same (not run). #64 refuses, before execution, a result Schema that does not round-trip;
size is known only afterwards.

## Procedure (inside the executor's run wrapper, after the closure settles)

1. Success with value v: encode v with the success Schema. Declared failure e: encode e with the error Schema.
   Any other failure or an abort: as revision 6, §7.4 and §7.5; this design does not apply.
2. If encoding fails, or the encoded bytes exceed the configured bound (at or below the server's message
   limit), build a LOST record: run name, whether the closure succeeded or failed, and the reason (encode
   failed, or size and bound). Never the value, nor an encoder message that could quote it. The record's own
   size has a fixed maximum; longer names are cut.
3. Give the LOST record to the SDK as a TerminalError with a reserved metadata key. It is journaled as the
   run's completion, so replay does not start the closure.
4. When the race consumes a LOST record, live or on replay, the awaiting fiber receives a DEFECT of a
   reserved, exported class with the record's fields. A record for a fiber that no longer waits is delivered
   to no fiber, as every other result is (C21, M1).
5. If the defect reaches the root, the outcome is a defect: Restate retries, then pauses (#118). Each retry
   replays the record. Code that catches defects on purpose may compensate and go on; the outcome is then
   whatever the handler returns, and no violation is recorded.
6. #64's round-trip check when the endpoint is built also covers the declared error Schema.

## Claims ledger

| # | Claim | Backing |
|---|---|---|
| L1 | A closure that settled is never executed again because of the form of its result or declared error | Argument, not yet checked. Planned: live fixture, bounded search, proof |
| L2 | A closure may still execute again after a crash before the server acknowledges the record | Revision 6 S16(d), (e) |
| L3 | The awaiting fiber never receives the outcome as a success, a declared failure or an ordinary typed error | Argument, not yet checked. Planned: proof of classification |
| L4 | `Effect.retry` and the typed-error combinators do not catch it, so they do not reissue the run | Probe (`probe.mjs`, `probe-out.txt`): retry, catch, catchTag, orElseSucceed, option, ignore, result. Control: the typed variant is retried (4 charges) or swallowed |
| L5 | Code can catch it on purpose and compensate once | Probe: catchDefect. Live fixture planned |
| L6 | If nothing catches it, the invocation ends up paused, not failed | Argument from #118 and #65 |
| L7 | The record never holds the value | Argument. Planned: a fixture with a marker value and an encoder that quotes it |
| L8 | Live and replay deliver the same defect at the same point | Argument from S1 and journal order |

Known not to hold: the defect is NOT always seen. In the probe, `Effect.race` with a successful sibling and a
forked fiber that nobody joins both dropped it, and `Effect.exit` turns it into a value. The typed variant does
the same. `acquireRelease(charge, refund)` runs no refund in either variant, because acquisition did not succeed.
#70's "Done when" asks for a fixture in which compensation registered on success runs; this design does not meet
that wording, and relies on L5 or an operator instead.

## Restrictions

| Restriction | Why believed harmless | Challenge |
|---|---|---|
| The handler cannot get the value back | The value was never saved | The refund needs the charge id that was in the lost result |
| A lost declared failure is a defect, although the author declared the error | Its content is gone | A handler that would have treated the failure as "declined" now pauses |
| The round-trip check samples generated values | A Schema is usually uniform | A refinement that fails only on rare values |
| Results nobody awaits are dropped | Same as every result | A race loser that charged and lost its result |

## Prior art

AWS Step Functions, `States.DataLimitExceeded`
(https://docs.aws.amazon.com/step-functions/latest/dg/concepts-error-handling.html): raised when a state's output
is over the quota; "A terminal error which cannot be caught by the `States.ALL` error type. However, you can catch
or retry `States.DataLimitExceeded` by explicitly specifying it". Adapted: here the unnamed case pauses instead of
failing the execution. Temporal fails the activity at its payload limit; at its gRPC limit it runs the activity
again until a timeout (https://docs.temporal.io/troubleshooting/blob-size-limit-error).

## Fallback

A typed error (option B): simpler types, but `Effect.retry` repeats the effect.
