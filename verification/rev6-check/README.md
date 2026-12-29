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
  first, unmerged gate and is superseded by `tier.mjs`. `quotient.mjs`
  groups the programs that `tier.mjs` searches once per class.

## Running the tier

    node tier.mjs <fibers> <statements> <ops> [workers] [nodeCap]
      [main|clock] [--shard k/n] [--out FILE] [--budget SECONDS]
      [--no-quotient]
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

The tier searches one program per class (`quotient.mjs`, de-13). A
straight-line program has one fiber whose whole body is `run`, `sleep`,
`call`, `clock` and `draw` statements. Its class is every program that
differs from it only in its runs' `behaviour` fields. The class's
representative is the member whose runs all behave `ok`, and the tier
has it at an index of its own. Every other program is a class of its
own. `tier.mjs` searches the representative once and writes a record for
every member: the representative's record with the member's own `index`
and `program`. The record format and the report don't change. A member's
record counts its representative's nodes and leaves, as if it had been
searched. "Reductions in force" gives the argument that the records are
the ones searching each member would give. At 2 fibers, 3 statements and
3 operations, 25,260 of the 39,619 programs are straight-line. `tier.mjs`
ends its progress output on stderr with `searched R representatives for
P programs`, counting only what this invocation searched. Each worker
counts its own calls of the search and sends the count with each
class's records, so `R` counts the searches behind the records kept.

- `--shard k/n` runs only the programs whose representative's generator
  index is `k` modulo `n`, so a class is never split across shards.
  `selected`, `programsByIndex` and `missing` in `tierlib.mjs` share this
  rule, so `tier.mjs`, `tier-merge.mjs` and the record checks agree on
  which shard holds an index. Options go after all six positional
  arguments.
- `--no-quotient` turns the reduction off. Every program is then
  searched and is a class of its own, so `--shard k/n` keeps the
  programs whose own index is `k` modulo `n`. In this mode no program
  is passed to `representativeOf`, so the tier searches the generator's
  programs exactly as they come, even if the mapping were faulty.
- The reduction applies to the main tier only. In the clock tier,
  `selected` and the shard rule behave as under `--no-quotient`: every
  program is searched and keeps its own index. The argument in
  "Reductions in force" doesn't depend on the clock readings, but
  `quotient.check.mjs` searches only under main-tier limits (readings
  {0}), and the owner's evidence also comes from the main tier. So the
  clock tier waits until the oracle has run under its limits (readings
  {0, 2, 3}). Extending it is a later task.
- `--out FILE` makes the main thread append each finished record to
  `FILE` as one JSON line. A rerun with the same arguments skips the
  programs already recorded, so a stopped job resumes. A class whose
  members all have records isn't searched again. A class with some
  members recorded is searched once more, and only the missing members'
  records are appended. A last line cut short by a kill is removed
  first. The report covers every record in the file.
- `--budget SECONDS`, from 0 to 86400, stops the run when that much
  time has passed since `tier.mjs` started, counting the time spent
  reading the record file. The main thread terminates every worker,
  keeps the records already appended and writes nothing for the
  programs still running. A record can't be half-written: only the main
  thread appends, one whole line per write, and the stop runs between
  writes. A worker sends one message per class, holding every member's
  record, and the main thread appends them all in the one callback that
  receives it, so the stop can't fall inside a class it has accepted. A
  class whose representative was still running gets no new records.
  `tier.mjs` then prints `unfinished <index>` for each program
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
- for `tier.mjs`, a record with another cap or an index its shard
  doesn't own in the run's mode. A file written in the other mode, or
  by code from before the reduction, is refused if it holds such an
  index, and resumes if it doesn't. An unsharded file is never refused
  on this ground, since the whole tier owns every index in both modes.
  Its records are the same in either mode, so resuming it is sound. On
  GitHub the cache keys include the checker's tree hash, so files from
  older code never meet newer code there;
- for the merge, records with different caps, or a last line cut short.

## Running the tier on GitHub

`.github/workflows/tier.yml` runs the sharded tier on GitHub's free
runners. That file is only on `main`: if this branch has a copy that
differs, its pull request conflicts and GitHub runs no checks on it. To
start the tier, open the Actions tab, choose the Tier workflow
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
  predicates, with a count of the different walks; the smallest rejected history for one
  predicate; and replaying a path that `tier.mjs` printed.
- `random.mjs`: the seeded random generator that the sampling tools share. It replaced a faulty
  generator on 2026-12-28. The faulty generator began to repeat after 12,000 to 15,000 draws, so
  a run of `random-walks.mjs` with 30,000 walks made only 3,876 different walks. The same run
  with the new generator makes 29,488 different walks.

## Self-checks (each shown able to fail)

| Check | Command | Its control |
|---|---|---|
| Predicates accept correct and reject violating histories | `node predicates.test.mjs` | each predicate has its counterexample |
| Monitors agree with predicates | `node monitors.test.mjs` | blind S7, P2 and S12 monitors must disagree |
| Equal state keys have identical futures | `node statekey.check.mjs` | `... broken` drops true time and must fail |
| The SDK's own commands are traced as `sdkIssue` | `node sdkissue.check.mjs` | failed on its witnesses before `env.mjs` emitted the event |
| A run whose result was consumed is never aborted by its deadline, in the freeze too (#59) | `node freeze.check.mjs` | failed on its #59 witness, in the exhaustive walk of that witness's prefix (4 late aborts in its 109 continuations) and on the 1-3-2 walks before `consumeFrozen` marked the run consumed, and again with that fix reverted |
| Clock readings and ticks change nothing else | `node slice.check.mjs readings` / `ticks` | `readings-control` and `ticks-control` must fail |
| Search counts, cap and key | `node merged.test.mjs` | failed on old search |
| Merging hides no failure | `FREEZE=1 node merged.check.mjs 4 150000` | below |
| Merging adds no boundary tag | `FREEZE=1 node merged.check.mjs 4 150000` | `FREEZE=1 SPURIOUS_TAG=1 node merged.check.mjs 4 150000` must exit 1 |
| Every mutant differs from the base model | `witnesses.mjs` (`replayWitness`) | each witness differs by construction |
| Verdicts | `node tick.check.mjs 2 2 2` | `node tick.check.mjs control 1 2 1` |
| Shards, record files and resume give the same report | `node tier.test.mjs` | failed before `tierlib.mjs` existed; checks rejected records, a duplicate and a missing index |
| A budget stops a run and a resume finishes it | `node budget.test.mjs` | a `budget.mjs` whose timer never fires must fail |
| One search per class: class rule, shard rule in both modes, each mode's records equal to the programs' own searches, the searches counted where they are made, resume, a stop inside a class | `node quotient.test.mjs` | runs the two controls below and requires exit 1; failed with every program its own class, with members given the representative's `program`, with resume ignoring recorded indices, with a second search per class, with every copied failure emptied, with `workShare` posting one message per member, and with a `representativeOf` that changes its argument in place (`--no-quotient` fails too when it calls the mapping) |
| The members of a class have equal records | `node quotient.check.mjs quick` (`full` by the owner) | `quick noEntryCheck` fails step 1, `quick wrong-deadline` fails step 2; `quick` failed step 1 with a `record` that added 1 to `leaves` |
| `tools/random.mjs` repeats at most 20 of its first 100,000 draws, and no script here uses `*` with a number above 2^21, because multiplying a 32-bit seed by such a number can lose the product's low bits | `node random.test.mjs` | failed with the faulty generator that `random.mjs` replaced, which repeated 85,531 of its first 100,000 draws |

`merged.check.mjs` also compares boundary coverage: the tags reached over
every leaf of the unmerged search against those over every leaf arrival of
the merged one. A tag only the merged search reports fails the check. A
tag only the unmerged search reaches is a known gap, counted and printed
in one summary line: merging an interior node explores only one past's
continuation. Its controls must exit 1: `UNSOUND_KEY=1` merges on the
monitor states alone, ignoring the model state, and `SPURIOUS_TAG=1` adds
a made-up tag to the first compared pair's merged coverage.

`quotient.check.mjs` is the oracle of the one search per class. It
shares no logic with `quotient.mjs`. It groups programs by its own rule
(one fiber, only the five kinds, keyed on the body with every
`behaviour` removed) and searches every member itself, through
`explore` under the tier's main-tier limits (`limitsFor`). A
straight-line program with no run is a class of one, and it is searched
and counted like any other class.

1. All members of a class have equal records: nodes, leaves, cap
   status, the failing statements with their `msg` and witness path,
   and boundary counts. The record they are held to is the one the
   tier would copy: `tierlib.mjs`'s `record` of the class's member
   whose runs all behave `ok`. That record must also name its own
   index, program, tier and cap. So a fault in how `record` builds a
   record fails here, as well as a fault in the search.
2. Each program's record equals the record of
   `representativeOf(program)`. The representative is a member of the
   program's own class and the argument is left unchanged. Any other
   program must come back as the very same object, with its text as it
   was before the call, so a mapping that changes it in place or
   returns an equal copy fails.
3. Each witness path, replayed on its own member's program, reaches a
   leaf where `predicates.mjs` fails the same statement id.
4. It prints the classes and members compared at each bound, and fails
   when a bound compares none or fewer than its pinned counts.

`quick` compares every straight-line class at 1-2-1: 52 classes, 142
members, with 119 other programs checked by step 2. It took 40 s on
2026-12-10, with the extra `record` search per class. `full` compares every one at 2-2-2 (pinned at 133 classes,
871 members), then a selection at 1 fiber, 3 statements and 3
operations. The selection draws only from classes whose body has
exactly three statements and at least one run, in the order of the
SHA-256 of seed 13 and each class's key:

- by the owner's ruling R1, all 343 members of the one class of three
  runs with no deadline (1,504 nodes a member). It is picked first and
  kept out of the two picks below, so no class is compared twice. The
  check fails unless there is exactly one such class, it has 343
  members and its first member issues all three runs;
- 20 classes whose member searches fit 100,000 nodes in all, every
  member compared;
- 3 more classes with three runs, all issued, whose first member's
  search fits 100,000 nodes. A three-run class has 343 members. A run
  with deadline 2 is never issued, and one deadline-1 run takes a
  member to 69,333 nodes (about 7 minutes). So in these 3 classes only
  the 7 members whose runs all share one behaviour are compared, which
  puts each behaviour at every run. The check fails unless each of
  the 3 has all 7.

It prints how many runs each selected class issues, then the distinct
classes and members compared at three statements. It fails below 24
classes or 504 members (20 classes of at least 7 members, 3 of 7 and
one of 343). With one whole class and 7 members in each sampled one,
those floors can be met only when all 20 cheap and all 3 sampled
classes were found. At about 160 to 300
nodes a second, `full` takes several hours. Most of it goes on the 2-2-2
classes with two deadline-1 runs (64,257 nodes each, 49 members), and
the 343-member class adds about 30 to 55 minutes.

The controls must exit 1. `quick noEntryCheck` searches under the
mutant whose wrapper enters an aborted closure, so a behaviour is read.
`[run r1 ok]` and `[run r1 retryable]` then differ (2,283 nodes against
1,259), and step 1 reports it. `quick wrong-deadline` maps each program
to the representative with every run's deadline set to 1, and step 2
reports `[run r1 ok]` at 64 nodes against 1,085.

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
- One search per class of straight-line programs (`quotient.mjs`,
  de-13), meant to be exact, in force in the main tier only (see
  "Running the tier"). The argument is a strong bisimulation that
  projects out the unread field (D. Park, "Concurrency and automata on
  infinite sequences", LNCS 104, 1981). Weiser's slicing criterion
  (M. Weiser, "Program slicing", IEEE TSE 10(4), 1984) says which
  observations it must keep: everything a record holds.

  Where `behaviour` is read. The model reads a run's `behaviour` in two
  places, both in `env.mjs` and both on a closure that was entered:
  `settleClosure`, offered as a `settle:` choice only for a wrapper in
  state `entered`, and `reactToAbort`, which returns at once unless the
  wrapper is `entered`. `stateKey` leaves out `opText`, where the field
  lives. No monitor or predicate reads it. A leaf's history carries the
  program, but `predicates.mjs` and `monitors.mjs` never mention
  `behaviour`.

  Why no closure is entered. No statement in a straight-line program
  waits for anything. The root runs its whole body in its first turn:
  it issues each run, sleep and call, reads the clock, draws, and
  reaches the end. Its exit releases every run it started and aborts the
  run's signal before any closure can start. When the SDK then asks the
  wrapper for the closure, the wrapper sees the aborted signal and
  refuses to call it (C17). A refusal settles the run as `aborted`,
  whatever its behaviour. The same holds in the other cases:
  - A run refused early by its deadline starts nothing. The refusal
    (`refuseOp` in `rules/statements.mjs`) settles the run and sets the
    root's `unwind`. The root doesn't run the rest of its body: in the
    same `stepFiber` call, its next step is an unwind step, which pops
    the body's only frame (a straight-line body has no `ensuring` or
    `uninterruptible` frame to stop at). The step after that finds no
    frame and finishes the fiber with the refusal's failure.
    `finishFiber` releases every operation the root started, so each
    run issued before the refusal is released in that same turn, before
    any closure can enter.
  - A retry or a resumed attempt replays the journal. The root runs the
    same body in one turn again, issues the same commands, and exits,
    releasing every run before any closure can enter. No journal entry
    can come from a closure, since none ran. The journal holds only
    refusals, deadlines, cancels, sleeps, calls and samples, none of
    which depends on `behaviour`.

  Why the merged search gives every member the same record. Two members
  differ only in their runs' behaviours. No step reads them, so from
  related states `choices` offers the same choices in the same order,
  and each step leads to states equal apart from that field. That
  relation is a strong bisimulation. `merged.mjs` keys a node on
  `stateKey` and the monitor states without the program, and both are
  equal on related states. So the search merges at the same nodes,
  pushes children in the same order, reaches the node cap at the same
  node and arrives at the same leaves in the same order. At each leaf
  the observations a record holds (the monitors' verdicts, each first
  witness's path and `msg`, and `boundaries(history)`) don't read
  `behaviour`. The counts, the cap status, the failures and the boundary
  tags therefore agree.

  Evidence: in the 3,985 records that run 48575172985 finished, 317
  groups of straight-line programs differ only in `behaviour`, and in
  every group the records agree. `quotient.check.mjs` (see
  "Self-checks") checks the claim at 1-2-1 and 2-2-2 and on a seeded
  selection at three statements. Its `noEntryCheck` control shows that
  `behaviour` becomes visible as soon as an aborted closure is entered.
  The reduction must be reopened if the model starts reading `behaviour`
  anywhere else, or lets a closure enter in a straight-line program. The
  argument is due an independent adversarial review before a full tier
  relies on it.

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
