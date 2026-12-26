# durable-effect: agent instructions

Replay-safe Effect handlers on Restate. Read this before working in the repository.

Plans: issues

Write designs and implementation plans as GitHub issues. Don't commit them as files (see Records).

## Records

- Decisions, deferrals and findings are GitHub issues under an `epic`, with a `tier: N` label or a
  status label (`decision`, `deferred`, `candidate`, `spike`). A deferral states its reason and what
  would reopen it. Where an issue's spec is a comment, the issue body says which comment.
- The v1 design is the spec comment on #1. The v1 epic, #21, links every decision.

## Project rules

- Build on `@restatedev/restate-sdk` directly. Never add a dependency on
  `@t0ster/restate-effect`. Its design ideas may be re-implemented with credit; its code is not
  copied.
- Use bun to install packages and to run scripts and tests. Tests that check behavior on a specific
  runtime (Node support) run on that runtime. `spike/` is throwaway and uses npm and Node.
- Pin exact versions of every dependency and commit the lockfile. Review every
  upgrade, including its behavior changes, before you take it.
- Follow the effect-v4 and readable-functional-code skills (typescript.md):
  - no v3 Effect names, no throwing in core code, decode instead of asserting;
  - at most depth 3, 8 branches, 30 lines and 8 local bindings per declaration;
  - at most 250 lines per module and 80 columns per line;
  - arrow functions and named steps;
  - TSDoc on every export, checked by a syntax-tree gate;
  - never a lint-disable comment.
- Follow test-first. Show that every gate and lint can fail (gate-integrity).
- Any component that decides, orders or guarantees something (the time rule, the guard, replay
  behavior) is checked by an oracle or property test that shares no logic with the implementation,
  and has a provenance entry that says which published source the component comes from
  (compose-published-primitives).
- New or changed algorithmic designs, and the claims made about them, are reviewed by an
  independent reviewer who decides each claim afresh from primary evidence and does not defer to
  the author's reasoning (adversarial-procedure-review). Check each finding against the evidence
  before acting on it. Close it with a fixture or oracle property; a document edit is not enough.
- Follow the evidence standard on #48 (comment 7140679186), also called the pyramid of proof.
  The base is live fixtures with failing controls, the middle is the bounded exhaustive search,
  and the top is a machine-checked proof, with tests that compare the proved model with the
  shipped code. A higher layer never replaces a lower one, and a claim needs every layer whose
  rule applies to it. Before recommending evidence, open the standard and list what it requires
  beside what you propose. Label anything less as an exception and give the reason.
- When you find a mistake, say what it was, where else it occurs and how you checked, what allowed
  it, how you fixed it, and what now prevents it. Prefer a check that can fail over a written
  reminder.
- Run the humanized-prose-review skill on every piece of prose another person will read (design
  docs, issues, issue comments, READMEs, this file, PR descriptions) before filing, committing or
  publishing it. When a commit changes such prose, put the review's most significant catalog
  entries in the commit body. For a commit message itself, run only the skill's linter,
  `tell_lint.py --plain`.

## Review by eye

These rules have no tool check yet:
- named steps in place of inline lambdas;
- comments that explain why, in plain words;
- no time, randomness or timers read outside the durable services in handler code.
