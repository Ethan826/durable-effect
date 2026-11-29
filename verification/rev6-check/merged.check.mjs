// Checks that merging hides no failing statement (issue #48, step 7). On
// small programs, under the base model and under every mutant, the merged
// search (merged.mjs, monitors) must report exactly the statements that a
// full, unmerged search reports when it judges every history with the
// history predicates (predicates.mjs). Exits 1 on any difference.
//
// It also compares boundary coverage: the tags of predicates.mjs's
// `boundaries` over every leaf of the unmerged search, and over every leaf
// arrival of the merged one. A tag only the merged search reports is an
// error. Merging an interior node explores only one past's continuation,
// so a tag reached only along merged-away paths is counted as a gap, not
// an error; gaps are summarised in one line.
//
//   FREEZE=1 node merged.check.mjs [programs] [nodeCap]
// Run it with FREEZE=1, so monitor states are deep-frozen and any write
// to a shared state throws. Its controls must exit 1: UNSOUND_KEY=1
// (merged.mjs merges on monitor states alone) and SPURIOUS_TAG=1 (a
// made-up tag is added to the first compared pair's merged coverage).
import * as model from "./model.mjs";
import { predicates, boundaries } from "./predicates.mjs";
import { explore } from "./merged.mjs";
import { mutantWitnesses } from "./witnesses.mjs";

const programCount = Number(process.argv[2] ?? 12);
const cap = Number(process.argv[3] ?? 400_000);
const spurious = process.env.SPURIOUS_TAG === "1";
const options = (mutant) => ({ mutant, limits: { readings: [0] } });

const addTags = (tags, state) => {
  for (const tag of boundaries(model.history(state))) tags.add(tag);
};

// Judges one leaf of the unmerged search into `failing` and `tags`.
const judgeLeaf = (state, failing, tags) => {
  const history = model.history(state);
  for (const p of predicates) if (p.check(history) !== null) failing.add(p.id);
  for (const tag of boundaries(history)) tags.add(tag);
};

// Every history of one program, unmerged; returns the failing ids and the
// boundary tags reached, or null if capped.
const unmerged = (program, opts) => {
  const failing = new Set();
  const tags = new Set();
  const stack = [model.initial(program, opts)];
  let visited = 0;
  while (stack.length > 0) {
    if ((visited += 1) > cap) return null;
    const state = stack.pop();
    const next = model.choices(state);
    if (next.length === 0) judgeLeaf(state, failing, tags);
    for (const c of next) stack.push(model.step(state, c));
  }
  return { failing, tags };
};

// The merged search, with the boundary tags over every leaf arrival.
const merged = (program, opts) => {
  const tags = new Set();
  const collect = (state) => addTags(tags, state);
  const { failures } = explore(program, opts, Infinity, collect);
  return { failing: new Set(failures.keys()), tags };
};

const sameSet = (a, b) => a.size === b.size && [...a].every((x) => b.has(x));
const minus = (a, b) => [...a].filter((x) => !b.has(x));

// A fixed spread of small programs: every k-th program at 2 statements.
const pick = () => {
  const all = [...model.programs({ fibers: 2, statements: 2, ops: 2 })];
  const stride = Math.max(1, Math.floor(all.length / programCount));
  return all.filter((_, i) => i % stride === 0).slice(0, programCount);
};

const totals = { compared: 0, withFailures: 0, skipped: 0, differences: 0,
  extra: 0, gaps: 0, missed: new Map() };

const label = (program, mutant) => `${mutant ?? "base"} ` +
  JSON.stringify(program);

const compareFailures = (full, got, program, mutant) => {
  if (full.failing.size > 0) totals.withFailures += 1;
  if (sameSet(full.failing, got.failing)) return;
  totals.differences += 1;
  console.log("DIFFERENT", label(program, mutant),
    "unmerged:", [...full.failing].join(",") || "none",
    "merged:", [...got.failing].join(",") || "none");
};

const compareTags = (full, got, program, mutant) => {
  const extra = minus(got.tags, full.tags);
  if (extra.length > 0) {
    totals.extra += 1;
    console.log("EXTRA TAGS", label(program, mutant),
      "merged only:", extra.join(","));
  }
  const missed = minus(full.tags, got.tags);
  if (missed.length > 0) totals.gaps += 1;
  for (const tag of missed) {
    totals.missed.set(tag, (totals.missed.get(tag) ?? 0) + 1);
  }
};

const comparePair = ([program, mutant]) => {
  const full = unmerged(program, options(mutant));
  if (full === null) { totals.skipped += 1; return; }
  const got = merged(program, options(mutant));
  if (spurious && totals.compared === 0) got.tags.add("control:spurious");
  totals.compared += 1;
  compareFailures(full, got, program, mutant);
  compareTags(full, got, program, mutant);
};

// Small programs under every model, plus each mutant's witness program
// under the base model and that mutant, where a failure is known to exist.
const pairs = [
  ...pick().flatMap((program) => [undefined, ...Object.keys(model.MUTANTS)]
    .map((mutant) => [program, mutant])),
  ...Object.entries(mutantWitnesses).flatMap(([mutant, w]) =>
    [[w.program, undefined], [w.program, mutant]]),
];
pairs.forEach(comparePair);

const byCount = ([, a], [, b]) => b - a;
const tagWithCount = ([tag, n]) => `${tag} (${n})`;
const mostMissed = [...totals.missed].sort(byCount).slice(0, 5)
  .map(tagWithCount).join(", ") || "none";
console.log(`compared ${totals.compared} (program, model) pairs, ` +
  `${totals.withFailures} with failures, skipped ${totals.skipped} ` +
  `over the cap, ${totals.differences} different`);
console.log(`coverage: ${totals.extra} pairs with tags only the merged ` +
  `search reports; ${totals.gaps} pairs with a gap; most often missed: ` +
  mostMissed);
const ok = totals.differences === 0 && totals.extra === 0;
process.exit(ok && totals.compared > 0 ? 0 : 1);
