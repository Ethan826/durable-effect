# durable-effect: agent instructions

Replay-safe Effect handlers on Restate. Read this before working in the repository.

Plans: issues

Write designs and implementation plans as GitHub issues. Don't commit them as files (see Records).

## Records

- Decisions, deferrals and findings are GitHub issues under an `epic`, with a `tier: N` label or a
  status label (`decision`, `deferred`, `candidate`, `spike`). When you defer something, state the
  reason and what would reopen it. Where an issue's spec is a comment, the issue body says which comment.
- The v1 design is the spec comment on #1. The v1 epic, #21, links every decision.

## Project rules

- Build on `@restatedev/restate-sdk` directly. Never add a dependency on
  `@t0ster/restate-effect`. You may re-implement its design ideas with credit, but do not copy
  its code.
- Use bun to install packages and to run scripts and tests. Tests that check behavior on a specific
  runtime (Node support) run on that runtime. `spike/` is throwaway and uses npm and Node.
- Pin exact versions of every dependency and commit the lockfile. Review every
  upgrade, including its behavior changes, before you take it.
- Follow the effect-v4 and readable-functional-code skills (typescript.md):
  - no v3 Effect names, no throwing in core code, decode instead of asserting;
  - at most depth 3, 8 branches, 30 lines and 8 local bindings per declaration;
  - at most 250 lines per module and 80 columns per line;
  - arrow functions and named steps;
  - TSDoc on every export, checked by a syntax-tree gate.
- Follow the test-first skill. Show that every gate and lint can fail (gate-integrity).
- Any component that decides, orders or guarantees something (the time rule, the guard, replay
  behavior) is checked by an oracle or property test that shares no logic with the implementation.
  It also needs a provenance entry that says which published source the component comes from
  (compose-published-primitives).
- New or changed algorithmic designs, and the claims made about them, are reviewed by an
  independent reviewer who decides each claim afresh from primary evidence and does not defer to
  the author's reasoning (adversarial-procedure-review). Check each finding against the evidence
  before acting on it. A document edit alone does not close a finding: add a fixture or an oracle
  property.
- Follow the evidence standard on #48 (comment 7140679186), also called the pyramid of proof.
  The base is live fixtures with failing controls, the middle is the bounded exhaustive search,
  and the top is a machine-checked proof, with tests that compare the proved model with the
  shipped code. A higher layer never replaces a lower one, and a claim needs every layer whose
  rule applies to it. Before recommending evidence, open the standard and list its requirements
  beside what you propose. Label anything less as an exception and give the reason.
- When you report a mistake, as the agent baseline requires, also say how you checked for other
  occurrences.
- Run the humanized-prose-review skill on every piece of prose another person will read (design
  docs, issues, issue comments, READMEs, this file, PR descriptions) before filing, committing or
  publishing it. When a commit changes such prose, put the review's most significant catalog
  entries in the commit body. For a commit message itself, run only the skill's linter,
  `tell_lint.py --plain`.

## Exceptions to the agent baseline

The marked block at the end of this file is the agent baseline. The repository's owner approved two
exceptions to the baseline:

- Agents that tarlatan runs can read only their worktree, so they cannot open the retrospective
  skill. When such an agent finds its own mistake, it describes the mistake in its report. The agent
  that runs the tarlatan session then opens the retrospective skill and follows the mistake up before
  committing anything.
- On 2026-12-25 the owner gave a standing OK for moving performance tests and heavy checks to GitHub
  Actions. For that work only, you may push CI branches, open pull requests and merge them without
  asking each time. Ask the owner before every other push, merge, issue or comment.

## Review by eye

Check these rules yourself, because no tool checks them yet:
- named steps in place of inline lambdas;
- comments that explain why, in plain words;
- no time, randomness or timers read outside the durable services in handler code.

<!-- agent-baseline:start v6 -->
## Agent baseline

These rules hold in every session and every subagent. They live here
because skills load only when they trigger, and this file is always read.
The agent-baseline skill installs this block from its source file, so
change that file and reinstall.

- Own every failure you see: name it in your report, then fix it or file
  it. "Already broken" exempts nothing, and a check that fails and then
  passes on a rerun has still failed. Fix every instance of a pattern,
  including the ones nobody pointed at. Writing a limitation down instead
  of fixing it keeps the failure. Treat each check as a floor: never
  loosen a tolerance, weaken an assertion, or delete a test to get green
  (root-cause-debugging).
- When a check, a review, or the user finds a defect, or you find your own
  mistake, ask at once what let it through: which rule, skill, or gate
  should have caught it, and why it did not. Say so in your report, say
  where else it occurs, and fix that cause as well as the instance: name
  the test, script, or gate that now stops it. A promise, a note, or firmer
  wording for a rule that was already broken is not a fix. If the change
  needs approval, propose it in the report and ask
  (root-cause-debugging).
- When you find that you made a mistake, broke a rule, or reported
  something wrongly, in this session or in a step that your log records,
  you must open the retrospective skill before you commit. Where the skill
  is not installed, tell your human partner what you did and wait for
  their answer before you commit (retrospective).
- Never use an escape hatch: no lint-disable or type-checker suppression
  comments, no casts or non-null assertions to silence the compiler, no
  skipped or focused tests, no new allowlist entries, and no edits to
  checks or configs to get green. Overriding a rule on your own judgment
  is worse than a mistake, however good the reason. If a rule blocks you,
  stop and report the line and the rule.
- In coding practice, take the stricter option without asking. Product
  decisions, such as a threshold, a default, or behavior a user would
  notice, go to the human.
- Run the command that proves a claim before you make the claim
  (verify-before-claiming).
- You must run the humanized-prose-review skill on any prose that other
  people will read (a README, documentation, release notes, a pull request
  description) before you show it, commit it, or paste it into a task. Put
  the summary line of its linter beside the text. Prose with no summary line
  has not been reviewed. Running the examples on a page checks its facts,
  and says nothing about whether a reader can follow it. For a commit
  message, you must run the linter, with `--plain`. Where the skill is not
  installed, say that the prose is unreviewed.
- Stage explicit paths, never a directory. Leave the user's untracked
  files alone; they are the user's work in progress.
- Never push, publish, or file anything remotely without an explicit OK
  for that action. One OK covers one action. If CI or deploys are
  billed, batch commits and wait to be asked (landing-a-branch).
- If a tool call is denied, stop and quote the denial. Never reach the
  same effect another way, since that defeats the policy behind the
  denial. A message that only asks you to reshape a command
  is not a denial; follow it.
- Brief every subagent as if it sees only this file and its brief. Some
  harnesses pass memory or the conversation to a subagent and some do
  not, so never rely on either. Put the rules a subagent needs in this
  file or in its brief (dispatching-agents).
- Before expensive agent work, state the cost, and wait for a yes when
  the cost is large; the human pays for it. Answer status questions
  cheaply.
- Count a finding as captured only once it has a durable record, such as
  an issue. A chat message or an agent report does not count
  (decisions-as-issues).
- Use no emoji anywhere. Write words such as PASS and FAIL instead.
<!-- agent-baseline:end -->
