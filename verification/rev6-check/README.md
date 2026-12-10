# The step 7 check of design revision 6

The bounded exhaustive check of revision 6's rules and statements (#48; the published grammar,
bounds and exclusions are comment 7144185705). Plain Node ESM, no dependencies. Run from this
directory with Node 26.

## Parts

The three parts import nothing from one another.

- `env.mjs`, `rules.mjs`, `model.mjs`: the model of Restate and the SDK (from the assumptions
  register) and of revision 6's executor, as a nondeterministic state machine: `initial`,
  `choices`, `step`, `history`, `streamOf`, `stateKey`, `programs`, `MUTANTS`, `limits` (reduced)
  and `fullLimits`. Written by one author. The executor's code is in `rules/`, split into
  modules by section; `rules.mjs` re-exports its interface from them.
  `ticks.mjs` is the one place the tier's tick rule is stated; `tier.mjs`
  and `tick.check.mjs` both import it.
- `predicates.mjs`: one predicate per statement over a whole history; `monitors.mjs`: the same
  claims as online folds over the event stream. Written by a second author who never read the
  model. `HISTORY.md` fixes the history and stream format between the two.
- `merged.mjs`: exhaustive search that merges an interior node when its
  model key and every monitor state (without the indexed program `P`,
  fixed for the whole search) match one already explored. Leaves are not
  merged: each arrival at a leaf is judged and counted, so `nodes` counts
  interior nodes and `leaves` counts leaf arrivals. The node cap counts
  interior nodes explored. `tier.mjs` runs it over every program within
  bounds on worker threads (see "Running the tier"). `check.mjs` is the
  first, unmerged gate and is superseded by `tier.mjs`.

## Running the tier

    node tier.mjs <fibers> <statements> <ops> [workers] [nodeCap]
      [main|clock] [--shard k/n] [--out FILE] [--budget SECONDS]
    node tier-merge.mjs --bounds <fibers> <statements> <ops>
      --tier main|clock FILE...

`tierlib.mjs` does the work. Each program gives one record: its
generator index, tier, node cap, program, node and leaf counts, whether
it hit the cap, its first witness for each failing statement, and its
boundary tag counts. The report combines the records in index order. A
statement's witness comes from the lowest-index program that fails it,
and every program over the cap is listed. So the report is the same
whatever the worker count, the order records finish in, or the shards
they came from. Only the header's timing differs.

- `--shard k/n` runs only the programs whose generator index is `k`
  modulo `n`. Options go after all six positional arguments.
- `--out FILE` makes the main thread append each finished record to
  `FILE` as one JSON line. A rerun with the same arguments skips the
  programs already recorded, so a stopped job resumes. A last line cut
  short by a kill is removed first. The report covers every record in
  the file.
- `--budget SECONDS`, from 0 to 86400, stops the run when that much
  time has passed since `tier.mjs` started, counting the time spent
  reading the record file. The main thread terminates every worker,
  keeps the records already appended and writes nothing for the
  programs still running. A record can't be half-written: only the main
  thread appends, one whole line per write, and the stop runs between
  writes. `tier.mjs` then prints `unfinished <index>` for each program
  with no record, in index order, and `TIER STOPPED`. It prints no
  report and exits 3. If every program already has its record when the
  time runs out, and only a worker's `done` message is still to come,
  the run is complete: the workers are terminated and `tier.mjs` prints
  the report and exits as usual. A rerun with `--out` resumes, with or
  without a budget, and ends with the same report as a run never
  stopped. A program cut off starts again from the beginning, so one
  that takes longer than the budget never finishes. When a run that had
  work left stops without finishing a single program, `tier.mjs` says
  `no program finished within the budget` on stderr. With `--budget 0`
  it runs nothing and exits 3, unless no program is left to run; then
  it prints the report as usual. The arguments and the record file are
  checked first, so a bad file still exits 2. `budget.mjs` holds the
  stopping logic and `budget.test.mjs` checks it.
- `tier-merge.mjs` reads the files of every shard and prints the same
  report, with `merged from N files` in place of the timing. Before the
  verdict it lists any program of the tier that no file has (`missing`)
  and any record whose index is outside the tier (`unexpected`).

Record files are written by `tier.mjs`. Their validation is there to
catch a truncated or corrupted file and records from a different run
(tier, cap, shard or program). It does not catch a deliberately forged
record: beyond these checks, a record's internal consistency is not
verified.

The merge's verdict is the first that applies:

1. `TIER FAILS` if a statement fails or a program is over the cap;
2. `TIER INCOMPLETE` if an index is missing or unexpected;
3. `TIER PASSES` otherwise.

`tier.mjs` ends `TIER FAILS` or `TIER PASSES` by the first rule alone.

Both tools exit 1 on a failing statement or a program over the cap, and
the merge also on a missing or an unexpected index. Otherwise they exit
0 when the report is printed. A worker that dies (out of memory, say)
or exits before it is done, even with status 0, stops `tier.mjs` with
an error and exit 1, before the report; with `--out`, a rerun resumes.
A worker that the budget terminates is not an error: `tier.mjs` exits
3 if a program is left without a record, and otherwise prints the
report and exits 0 or 1 as usual. They exit 2, before any report, on:

- bad arguments (the usage is printed);
- a record file that cannot be read: missing, a directory, or
  unreadable (`tier.mjs` creates its file first, so for it also one it
  cannot create);
- a malformed line: not UTF-8, not JSON, or a field of the wrong type;
- a record whose node count is over its cap, or that is marked capped
  with a node count other than its cap;
- a record of another tier, a program that is not the generator's
  program at its index, or two records for one index;
- for `tier.mjs`, a record with another cap or an index outside its
  shard;
- for the merge, records with different caps, or a last line cut short.

## Running the tier on GitHub

`.github/workflows/tier.yml` runs the sharded tier on GitHub's free
runners. To start it, open the Actions tab, choose the Tier workflow
and press "Run workflow". The inputs are `ref` (the branch, tag or
commit to check, default `dossier-fuel`), `fibers`, `statements` and
`ops` (default 2, 3 and 3), `tier` (`main` or `clock`), `shards` (1 to
256, default 120), `workers` per shard (default 4), `cap` (default
2000000) and `budget`, the minutes each pass of a shard may run (1 to
320, default 300; pull requests use 300). Each shard runs
`tier.mjs --shard k/n --out records.jsonl --budget <seconds>`. The
step's limit is 330 minutes, so 320 leaves 10 to stop, save and upload.
Reading the record file and dealing the work count against both the
budget and that limit, but at the sizes run so far they take well under
10 minutes.

A shard runs in up to three passes, the jobs `shard`, `resume-1` and
`resume-2`, each after the one before. Every pass restores the shard's
newest records from the Actions cache and runs what is left. It then
saves the records under a key of its own (the run id, the attempt and
the pass), since a cache entry can't be overwritten, and uploads the
whole file as `tier-rec-<k>`, replacing the last pass's copy. A pass
whose shard the budget stops (exit 3, `TIER STOPPED`) still passes, and
the next pass resumes the shard. A shard that is already complete runs
nothing and passes in a minute or two. A resume pass runs even when a
shard failed in the pass before, so one broken shard doesn't hold the
others back. Each pass adds one line per shard to its job summary: the
pass, the shard, the attempt, the exit status, and the records restored,
held at the end and added. The line is written by a step of its own, so
a pass whose run step failed or hit its time limit still has one. A
pass whose shard stops having added none is a warning sign, not a
diagnosis. A program may take longer than the budget, or reading the
record file and dealing the work may have used the whole budget before
any worker started. The later passes still try the shard, and the
owner decides what to do after the run.

If the budget stops a shard in `resume-2`, that job saves and uploads
its records, then fails. The merge also fails, since programs are
missing. "Re-run failed jobs" then resumes the shard from those
records, and the merge runs again. If a shard fails or times out and
you rerun it, it also resumes from the records it saved, as long as
that cache entry is still there (GitHub evicts entries not used for 7
days); if not, it starts over. The report appears in the summary of the
run's merge job.

Before it looks for an earlier report, a manual run checks that the
commit's `tier.mjs` accepts `--budget`. A commit from before the budget
fails the plan job: manual runs of such commits are no longer
supported. If the tier passes, the full report is also uploaded as the
artifact `tier-report-<tree>-<fibers>-<statements>-<ops>-<tier>-<cap>`,
where `<tree>` is the git tree hash of this directory. If not, it is
uploaded as `tier-report-failed-<run id>`. When a manual run's code and
inputs already have a passing report that has not expired, the run
checks nothing and links to that report instead. Pull requests never
reuse a report this way. A pull request that changes this directory runs
the self-checks and the tier at 1 fiber, 2 statements and 1 operation
in 3 shards.

## Tools (`tools/`, run from this directory)

- `judge-witnesses.mjs`: judges every mutant's witness; the base must pass and the mutant fail.
  `witnesses.mjs` has 10 witnesses; on 2026-11-29, 9 of them are caught.
- `estimate-tier.mjs`: estimates a tier's cost from a seeded sample of programs. Run it before
  the 3-statement tier.
- `random-walks.mjs`, `smallest-witness.mjs`, `replay-path.mjs`: random walks through the
  predicates, the smallest rejected history for one predicate, and replaying a path that
  `tier.mjs` printed.

## Self-checks (each shown able to fail)

| Check | Command | Its control |
|---|---|---|
| Predicates accept correct and reject violating histories | `node predicates.test.mjs` | each predicate has its counterexample |
| Monitors agree with predicates | `node monitors.test.mjs` | blind S7, P2 and S12 monitors must disagree |
| Equal state keys have identical futures | `node statekey.check.mjs` | `... broken` drops true time and must fail |
| The SDK's own commands are traced as `sdkIssue` | `node sdkissue.check.mjs` | failed on its witnesses before `env.mjs` emitted the event |
| Clock readings and ticks change nothing else | `node slice.check.mjs readings` / `ticks` | `readings-control` and `ticks-control` must fail |
| Search counts, cap and key | `node merged.test.mjs` | failed on old search |
| Merging hides no failure | `FREEZE=1 node merged.check.mjs 4 150000` | below |
| Merging adds no boundary tag | `FREEZE=1 node merged.check.mjs 4 150000` | `FREEZE=1 SPURIOUS_TAG=1 node merged.check.mjs 4 150000` must exit 1 |
| Every mutant differs from the base model | `witnesses.mjs` (`replayWitness`) | each witness differs by construction |
| Verdicts | `node tick.check.mjs 2 2 2` | `node tick.check.mjs control 1 2 1` |
| Shards, record files and resume give the same report | `node tier.test.mjs` | failed before `tierlib.mjs` existed; checks rejected records, a duplicate and a missing index |
| A budget stops a run and a resume finishes it | `node budget.test.mjs` | a `budget.mjs` whose timer never fires must fail |

`merged.check.mjs` also compares boundary coverage: the tags reached over
every leaf of the unmerged search against those over every leaf arrival of
the merged one. A tag only the merged search reports fails the check. A
tag only the unmerged search reaches is a known gap, counted and printed
in one summary line: merging an interior node explores only one past's
continuation. Its controls must exit 1: `UNSOUND_KEY=1` merges on the
monitor states alone, ignoring the model state, and `SPURIOUS_TAG=1` adds
a made-up tag to the first compared pair's merged coverage.

## Reductions in force, each with its justification

- One clock reading except in the clock tier: `slice.check.mjs readings` holds on 28 programs.
- No ticks while only clock samples execute: a premise, "a clock reading completes within the
  inactivity timeout" (owner, 2026-11-24; register entry to be filed).
- No ticks for programs with no run that lack a sleep or a clock read:
  only R1's stall reads ticks, and it needs an executing run's closure.
  Ticks still move true time, which the predicates read (S8's P5), so the
  check is by verdicts: `tick.check.mjs` explores each program the tier
  runs without ticks under the base model and every mutant, with ticks and
  without, and requires the same failing statements. It selects the
  programs through `ticks.mjs`'s `dropsTicks`, the function `tier.mjs`
  uses, so it checks exactly the tier's set.

  The rule used to cover every program with no run. de-2 checked that
  wider set, and the figures below come from it. At 1 fiber, 3 statements
  and 1 operation it found a difference in programs with a sleep, an
  await and a clock read, so the owner decided (issue #49) that those
  programs keep their ticks. The owner's runs on the new set are recorded
  in the commit that made this change and in #49.
  - At 2 fibers, 2 statements and 2 operations it holds: 128 programs,
    ticks change the leaf count in 840 runs, none is over the cap, and in
    every comparison the failure sets are equal. This is a bounded result
    only. Samples record true time even without a clock read:
    `[sleep s1 0ms, await s1]` can sample true times 0 to 3 with ticks
    and only 0 without.
  - At 1 fiber, 3 statements and 1 operation (460 programs) it fails: the
    reduction is not exact. Ticks change the leaf count in 1,828 runs, and
    3 runs differ, all under the `deliveryAnchor` mutant with readings
    {0, 2, 3} on `[sleep s1 (1, 2 or 3 ms), await s1, clock]`. With ticks
    they fail S8.P5 and S8.P6, without ticks only S8.P6, so dropping ticks
    hides an S8.P5 failure. 20 runs are over the cap: one program
    (`sleep s1 3ms`, then `await s1` inside `uninterruptible`) under the
    base model and 19 mutants. The base model shows no difference in the
    comparisons that completed; its run of that program is unchecked.
  - de-2's control, `hostTime`, made a clock statement add the host clock
    to L. At 1-3-1 it found 24 runs that differ, all in programs with
    both a sleep and a clock read, so it cannot fail in the new set.

  The control is now `hostTimeLink`: a sleep link is shortened by the
  host clock. At 1 fiber, 2 statements and 1 operation (64 programs in
  the new set) it finds 6 runs that differ, on `[sleep s1 (1, 2 or 3 ms),
  await s1]` in both readings sets. Each fails S2 with ticks (the 3 ms
  sleep also fails S8.P3P9) and fails nothing without. With its hunk in `rules/statements.mjs` reverted, it finds
  none and exits 1.

  `slice.check.mjs ticks` compares the executor's histories with ticks
  and without, with `sample.trueTime` and the warnings projected away, on
  3 named programs and 20 drawn from the 1,882 programs with no run at 2
  fibers, 3 statements and 3 operations. It draws from all programs with
  no run, a superset of the set the tier explores without ticks. A drawn
  program is kept only if ticks add leaves to its tree; too few draws, or
  a row with equal leaf counts, fails. It holds with no vacuous row.
  `ticks-control` runs it on programs with a run, where ticks are
  observable; 4 of 5 differ.
- Fewer ticks while nothing can observe them (`observableTicks`): a coverage reduction, not
  exact, documented in `env.mjs`.

## Results so far (`results/`)

- `tier.mjs 2 2 2`: all 1,052 programs at 2 fibers, 2 statements, 2 operations. Run 1 found a
  model bug (closing ran a turn during the freeze); run 2, after the fix, passes: 10,181,831
  nodes, none over the cap. Boundaries not reached at this size: a cancel during unwinding, a
  compensation send, a race's loser, an uninterruptible region. They need 3 statements.
  Run 3 (2026-11-26), with ticks kept for programs that have a sleep and a clock read
  (`ticks.mjs`), passes with the same node count: at these bounds ticks change no tree of
  those 8 programs.
- `merged.check.mjs`: 92 (program, model) pairs, 23 with failures, 0
  different; 12 pairs over the unmerged cap were skipped. No pair has a
  boundary tag that only one search reaches. The unsound control (monitor
  states alone) finds 3 differences and exits 1: S4 under
  `deadlineByLocalSettle`, and S8.P5 under `rev5Credit` and
  `deliveryAnchor` on `[sleep s1 2ms, sleep s2 2ms, await s1, await s2,
  clock]`. `SPURIOUS_TAG=1` reports its tag and exits 1.

The 3-statement tier (39,619 programs) has not run yet; its cost is being estimated.
