// tierlib.mjs: the per-program work and the report of the step 7 tier
// (issue #48), for tier.mjs, tier-merge.mjs and tier.test.mjs. A record
// is one program's result as a plain JSON object; a record file holds
// one per line. combine reads records in index order, so the report
// depends only on the set of records, not on who produced them.
// selected's index counts every program of model.programs(bounds); shard
// { k, n } keeps the programs whose representative's index (quotient.mjs)
// is k modulo n (clock tier or no quotient: their own index). A record's
// failures map a statement id to { msg, path }, its first witness in
// search order; boundaries map a tag to its leaf arrivals. combine
// returns { error, total }; missing returns { missing, unexpected }, each
// increasing. readRecords checks each line against expected = { tier,
// cap, programs, anyIndex } (cap undefined: any cap; programs:
// programsByIndex; an index not in it is an error unless anyIndex) and
// returns { records, cut, error }: cut is the byte length of the whole
// lines when the last has no newline (it is dropped), else null; error
// names an unreadable file or the first bad line, else null. report's
// header is { tier, bounds, how }. The checks catch a truncated or
// corrupted file and records from another run, not a forged record.
import { appendFileSync, readFileSync } from "node:fs";
import * as model from "./model.mjs";
import { explore } from "./merged.mjs";
import { boundaries } from "./predicates.mjs";
import { dropsTicks, kinds } from "./ticks.mjs";
import { numbered } from "./quotient.mjs";

/** The shard that keeps every program of the tier. */
export const WHOLE = Object.freeze({ k: 0, n: 1 });
const show = (value) => JSON.stringify(value);

/** A program's limits in a tier: one clock reading but in the clock
 * tier, no ticks where ticks.mjs allows (README, "Reductions in force"). */
export const limitsFor = (program, tier) => ({
  readings: tier === "clock" ? [0, 2, 3] : [0],
  ...(dropsTicks(program) ? { ticks: 0 } : {}),
});

// The clock tier has only the programs with a sleep or a clock read.
const timed = (has) => has.has("sleep") || has.has("clock");
const inTier = (program, tier) => tier !== "clock" || timed(kinds(program));

/** Yields { index, program, rep } for each program of the tier in the
 * shard; rep: its representative's index (main tier, quotient) or index. */
export const selected = function* (bounds, tier, shard = WHOLE,
  quotient = true) {
  const all = () => model.programs(bounds);
  // Main tier only: the oracle has not run under the clock tier's limits.
  for (const entry of numbered(all, quotient && tier === "main")) {
    if (entry.rep % shard.n !== shard.k) continue;
    if (inTier(entry.program, tier)) yield entry;
  }
};

/** A map from each selected index to its program's JSON text. */
export const programsByIndex = (bounds, tier, shard = WHOLE,
  quotient = true) => {
  const programs = new Map();
  for (const { index, program } of selected(bounds, tier, shard, quotient)) {
    programs.set(index, show(program));
  }
  return programs;
};

const failureOf = ([id, { verdict, path }]) => [id, { msg: verdict.msg, path }];
/** Explores one program and returns its record, a plain JSON object;
 * mutant, for a self-check, names a model mutant. */
export const record = (index, program, tier, cap, mutant = null) => {
  const counts = {};
  const tally = (state) => {
    for (const tag of boundaries(model.history(state))) {
      counts[tag] = (counts[tag] ?? 0) + 1;
    }
  };
  const found = explore(program,
    { limits: limitsFor(program, tier), mutant }, cap, tally);
  // Through JSON, so a record in memory equals one read from a file.
  return JSON.parse(show({ index, tier, cap, program,
    nodes: found.nodes, leaves: found.leaves, capped: found.capped,
    failures: Object.fromEntries([...found.failures].map(failureOf)),
    boundaries: counts }));
};

const byIndex = (a, b) => a.index - b.index;
const repeatsLast = (r, i, all) => i > 0 && r.index === all[i - 1].index;
const firstDuplicate = (sorted) => sorted.find(repeatsLast)?.index ?? null;

const addFailures = (failures, r) => {
  for (const [id, { msg, path }] of Object.entries(r.failures)) {
    const first = failures.get(id);
    if (first === undefined) {
      failures.set(id, { count: 1, msg, index: r.index,
        program: r.program, path });
    } else first.count += 1;
  }
};

const addBoundaries = (counts, r) => {
  for (const [tag, n] of Object.entries(r.boundaries)) {
    counts.set(tag, (counts.get(tag) ?? 0) + n);
  }
};

const addRecord = (total, r) => {
  total.programs += 1;
  total.nodes += r.nodes;
  total.leaves += r.leaves;
  if (r.capped) total.capped.push({ index: r.index, program: r.program });
  addFailures(total.failures, r);
  addBoundaries(total.boundaries, r);
  return total;
};

/** Sorts records by index, rejects a duplicate index, and totals them. */
export const combine = (records) => {
  const sorted = [...records].sort(byIndex);
  const duplicate = firstDuplicate(sorted);
  if (duplicate !== null) {
    return { error: `two records for program ${duplicate}`, total: null };
  }
  const empty = { programs: 0, nodes: 0, leaves: 0, capped: [],
    failures: new Map(), boundaries: new Map() };
  return { error: null, total: sorted.reduce(addRecord, empty) };
};

const indexOf = (r) => r.index;
const numeric = (a, b) => a - b;

/** The selected indices no record has, and record indices not selected. */
export const missing = (records, bounds, tier, shard = WHOLE) => {
  const have = new Set(records.map(indexOf));
  const want = new Set();
  const absent = [];
  for (const { index } of selected(bounds, tier, shard)) {
    want.add(index);
    if (!have.has(index)) absent.push(index);
  }
  const notWanted = (index) => !want.has(index);
  return { missing: absent,
    unexpected: [...have].filter(notWanted).sort(numeric) };
};

// Fatal, so bytes that are not UTF-8 make the line malformed; ignoreBOM
// keeps a byte-order mark in the text, where JSON.parse rejects it.
const UTF8 = new TextDecoder("utf-8", { fatal: true, ignoreBOM: true });
const NEWLINE = 10;

// A whole line's bytes as a value, or null when malformed.
const decode = (bytes) => {
  try {
    return JSON.parse(UTF8.decode(bytes));
  } catch {
    return null;
  }
};
const isCount = (v) => Number.isSafeInteger(v) && v >= 0;
const isObject = (v) =>
  v !== null && typeof v === "object" && !Array.isArray(v);
const isTier = (v) => v === "main" || v === "clock";
const isWitness = (f) => isObject(f) && typeof f.msg === "string" &&
  Array.isArray(f.path);
const allValues = (o, test) => isObject(o) && Object.values(o).every(test);

// Every field, so a bad record cannot reach combine or the report.
const wellFormed = (r) => isObject(r) && isCount(r.index) &&
  isTier(r.tier) && isCount(r.cap) && r.cap > 0 && isObject(r.program) &&
  isCount(r.nodes) && isCount(r.leaves) && typeof r.capped === "boolean" &&
  allValues(r.failures, isWitness) && allValues(r.boundaries, isCount);
// explore stops with nodes === cap when capped; it may also end there.
const fitsCap = (r) => r.nodes <= r.cap && (!r.capped || r.nodes === r.cap);

// The merge reads indices outside the tier, for missing to report.
const programProblem = (r, expected) => {
  const program = expected.programs.get(r.index);
  if (program === undefined) {
    return expected.anyIndex === true ? null
      : `program ${r.index} is not selected`;
  }
  return show(r.program) === program ? null
    : `program ${r.index} is not the generator's program there`;
};

// Why a decoded line is not a record this run can use, or null.
const problem = (r, expected, seen) => {
  if (!wellFormed(r)) return "not a record";
  if (!fitsCap(r)) return `${r.nodes} nodes, capped ${r.capped}, cap ${r.cap}`;
  if (r.tier !== expected.tier) return `tier ${r.tier}, not ${expected.tier}`;
  if (expected.cap !== undefined && r.cap !== expected.cap) {
    return `node cap ${r.cap}, not ${expected.cap}`;
  }
  const wrong = programProblem(r, expected);
  if (wrong !== null) return wrong;
  return seen.has(r.index) ? `a second record for ${r.index}` : null;
};

// A missing file, a directory or an unreadable one is an error.
const readBytes = (file) => {
  try {
    return { bytes: readFileSync(file), error: null };
  } catch (cause) {
    return { bytes: null, error: `${file}: ${cause.message}` };
  }
};

/** Reads a record file, checking every line against the run. */
export const readRecords = (file, expected) => {
  const records = [];
  const { bytes, error } = readBytes(file);
  if (error !== null) return { records, cut: null, error };
  // Split as bytes, so cut stays a byte offset whatever the tail holds.
  const end = bytes.lastIndexOf(NEWLINE) + 1;
  const cut = end < bytes.length ? end : null;
  const seen = new Set();
  for (let at = 0, line = 1; at < end; line += 1) {
    const stop = bytes.indexOf(NEWLINE, at);
    const r = decode(bytes.subarray(at, stop));
    at = stop + 1;
    const why = problem(r, expected, seen);
    if (why !== null) {
      return { records, cut, error: `${file} line ${line}: ${why}` };
    }
    seen.add(r.index);
    records.push(r);
  }
  return { records, cut, error: null };
};

/** Appends one record to a record file as one line, in one write. */
export const appendRecord = (file, r) => appendFileSync(file, show(r) + "\n");

/** True when no statement fails and no program is over the cap. */
export const passes = (t) => t.failures.size === 0 && t.capped.length === 0;

const failureLines = ([id, f]) => [
  `FAIL ${id} in ${f.count} programs: ${f.msg}`,
  `  program ${f.index} ${show(f.program)}`,
  `  path ${show(f.path)}`,
];
const cappedLine = (c) => `  program ${c.index} ${show(c.program)}`;

/** The report's lines. */
export const report = (total, header) => [
  `== tier ${header.tier}, bounds ${show(header.bounds)}: ` +
    `${total.programs} programs, ${total.nodes} nodes, ` +
    `${total.leaves} leaves, ${header.how}`,
  ...[...total.failures].flatMap(failureLines),
  `over the node cap: ${total.capped.length}`,
  ...total.capped.map(cappedLine),
  `boundaries: ${show(Object.fromEntries(total.boundaries))}`,
  passes(total) ? "TIER PASSES" : "TIER FAILS",
];
