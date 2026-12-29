# Evidence for revision 7

durable-effect runs Effect handlers on Restate. Revision 7 is the next version of its design (#48). The executor, the part that runs a handler and replays it, is not written yet. This folder has the reviews and tests of one design decision, and a check of the revision 7 draft against its sources.

Claude agents did the reviews and wrote the scripts. Each reviewer started without having worked on the design.

## `lost-results/` (#70)

A step can succeed, for example by charging a card, and return a result that the executor cannot save. In that case the executor records the loss, and then runs the author's recovery or pauses the invocation (#70). The five versions of this design are `design.md` to `design-5.md`. Version 5 includes the fixes from the fourth review, so no reviewer has read its final wording.

| Folder | Version reviewed | Verdict | Main tests |
|---|---|---|---|
| `review/` | 1 | Approve with fixes | live tests (`run.sh`), a test of Effect alone (`effect-probe.mjs`) |
| `review-2/` | 2 | Reject | bounded search (`oracle.mjs`), a test of Schemas (`schema-probe.mjs`) |
| `review-3/` | 3 | Reject | bounded search (`oracle3.mjs`), a model of how an attempt ends (`model3.mjs`), live tests (`live/`) |
| `review-4/` | 4 | Approve with fixes | the same three, extended to version 4 (`oracle4.mjs`, `model4.mjs`, `live/`) |

The agent that wrote the design also wrote `probe.mjs` to `probe5.mjs`, to check the reviewers' main findings. Each `GRAMMAR.txt` gives the programs and bounds of the search beside it.

### What the tests don't show

- The live tests do not test an executor. The reviewers wrote plain Restate SDK handlers that do what the design says an executor would do.
- The searches run Effect 4.1.5 with a simulated journal. Two searches stopped early on some programs, at a limit on the number of histories: 48 of 2,450 programs in `review-3/` and 156 of 3,840 in `review-4/`.

### Running the scripts

Run `bun install` in the repository root and `npm ci` in `spike/`. The live tests need macOS on Apple silicon and use ports 20970 to 20989.

On 2026-12-27 we ran the five probes again from this folder, and the live tests in `review/` and `review-4/`. `probe.mjs` matched its recorded output. The other four probes had no recorded output, so we saved the output of this run. The live results matched the records with one exception. The `big` and `idle` tests in `review-4/` start two runs at once, `charge` and `ship`, and the two finished in a different order from the recorded one. We did not run `review-3/live/` or the searches again.

## `draft-check/` (#106)

- `citations.md` lists the claims that the revision 7 draft makes about other systems. A Claude agent checked each claim against the system's documentation on 2026-12-26.
- `conflicts.md` lists 57 places where the draft changes or contradicts #1, #37, #48 or #52. Its line numbers refer to the draft, which is not in this repository. The list is older than the decisions in #65, #70 and #116 to #120, which settle some of its items.

## Editing

We replaced paths from our computer with names such as `<repo>` and left out the log files, which each `run.sh` writes again. We did not edit the design versions, `citations.md` or `conflicts.md` in any other way. Those documents have not had the prose review that this project requires.
