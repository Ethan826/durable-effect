# Revision 7's peer citations, checked against the pages (#106, first half)

Read 2026-12-26 from the live pages, as text extracted from the HTML (no summarizing tool). "Exact"
means the quoted words are on the page.

| Draft line | Claim | Result |
|---|---|---|
| 56-58 | Temporal delivers a cancellation as an event in history | The cited anchor `#cancellation` does not exist. Cite the events reference for `WorkflowExecutionCancelRequested`, after reading it. |
| 60 | Azure: terminate runs no orchestrator code | Not checked here; no source given. Source it or drop it. |
| 60-61 | Restate's Sagas guide uses plain `ctx.call` | False. Its examples wrap client calls in `ctx.run`. |
| 195-198 | Temporal: the parent chooses whether to wait for a child | Supported. Child workflows "default to waiting for the cancellation to complete". |
| 198-199 | Restate: "you need to make sure compensations are idempotent" | Exact. |
| 198-199 | Restate: cancellation makes the callee run its compensations | Not stated as such. The page says "When you cancel long-running invocations, sagas undo previous operations to maintain consistency." Quote that. |
| 199-200 | Step Functions: stopping a parent does not undo a completed task | No source. Drop or source. |
| 248-250 | `States.DataLimitExceeded` is "A terminal error which cannot be caught by the `States.ALL` error type" | Exact, but incomplete: the page goes on "However, you can catch ...", so it is not uncatchable. Say so. |
| 250-253 | Azure: activity inputs and outputs must be JSON-serializable | Supported on the cited page. Its retry claim is not on that page (no "retry" there). |
| 253-256 | Temporal: a conversion failure fails the activity task, which is retried | Not on the cited page. Drop. |
| 327-330 | Temporal: "an activity's retry policy has a maximum" | Wrong as written. The page: "The default is unlimited." When a limit is set and exceeded, "the execution fails without retrying again". |
| 330-332 | Step Functions: 3 by default, "retries cease and normal error handling resumes" | Exact. |
| 332-333 | Lambda: "Use retry strategies within steps", and a dead-letter queue | Exact. |
| 333-335 | Restate: "throw terminal errors for compensation cases"; "automatically retries transient failures" | Exact. |
| 407-408 | Restate: immutable deployments; "Existing requests continue on the original deployment"; "violates the immutable deployment principle" | Exact. |
| 409-410 | Temporal: "inserts a marker into the Event History"; "pin your Workflows to specific revisions" | Exact. |
| 411-412 | Lambda: "Invoke functions with version numbers or aliases to pin executions to specific code versions" | Exact. |
| 412-413 | Azure: "Common versioning strategies include side by side deployment" | Exact. |
| 413-414 | Step Functions runs an execution on the definition it started with | Not on the cited page. Source it or drop it. |
| 472-474 | Temporal: timeouts are in the scheduling command and cannot change | Not confirmed on the cited page. Source it or drop it. |
| 476-478 | "Restate is the outlier" on settings changed from outside | The earlier review found this false. Not rechecked. Drop. |
| 540-541 | Azure: use `newGuid()` in place of `crypto.randomUUID()`; "Type 5 UUIDs" | Supported. The quote in the draft is shortened: the page says "Instead of the uuid module or the crypto.randomUUID() function, use the context object's built-in newGuid() method". |
| 542-543 | Azure: "won't catch all violations, and you shouldn't depend on it" | Exact words, wrong subject: the page says it about detecting multithreading faults, not randomness. |
| 543-545 | Temporal's sandbox replaces `Math.random`, and offers `uuid4()` | First half supported: "the sandbox replaces Math.random(), Date, and setTimeout() with deterministic versions". (The earlier review said the page had no sandbox text; it does now.) `uuid4` is not on the page. |
| 545-546 | Restate: `ctx.rand.uuidv4()` is seeded by the invocation id; not for secrets | Supported: "seeded by the invocation ID"; "Do not use this in cryptographic contexts." |
| 546-547 | Lambda durable functions put nondeterministic values in steps | Not on the cited page. Source it or drop it. |
