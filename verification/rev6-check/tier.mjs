// The exhaustive tier of the step 7 check (issue #48), run in parallel.
// Every program within the bounds is explored with merged.mjs under the
// published schedule, with two reductions: one clock reading except in
// the clock tier (slice.check.mjs readings), and no ticks for programs
// with no run that lack a sleep or a clock read (ticks.mjs, issue #49).
// tick.check.mjs checks that reduction by verdicts: see README.md. The
// per-program work and the report are in tierlib.mjs. A class of programs
// differing only in an unread field (quotient.mjs) is searched once.
//   node tier.mjs <fibers> <statements> <ops> [workers] [nodeCap] [tier]
//     [--shard k/n] [--out FILE] [--budget SECONDS] [--no-quotient]
//   tier: "main" (readings {0}) or "clock" (readings {0, 2, 3}, programs
//   with a sleep or a clock read only). The options need all six
//   positional arguments before them.
//   --shard k/n: the programs whose representative's generator index is
//   k modulo n (clock tier or --no-quotient: each program its own class).
//   --out FILE: the main thread appends each finished record to FILE as
//   one JSON line. Records already in FILE are not run again, so a
//   stopped run resumes; a last line cut short is removed first. The
//   report covers every record in FILE; tier-merge.mjs combines shards.
//   --budget SECONDS, 0 to 86400: once that much time has passed since
//   the start, stops the workers (budget.mjs), keeps the records appended,
//   prints "unfinished <index>" per program left, "TIER STOPPED", exits 3.
// Prints one FAIL line per failing statement with its first witness
// (from the program of lowest index that fails it), every program over
// the node cap, the boundary coverage and the totals. Exits 1 on any
// failure or any program over the cap, or when a worker exits
// unfinished; 2 on bad arguments or a record file that cannot be
// created or read, has a malformed line, or does not belong to this run
// (an index the shard does not own in this mode). FILE is created empty
// at start if absent. Progress goes to stderr, ending with this run's
// "searched R representatives for P programs".
import { isMainThread, parentPort, workerData } from "node:worker_threads";
import { availableParallelism } from "node:os";
import { appendFileSync, truncateSync } from "node:fs";
import {
  WHOLE, appendRecord, combine, passes, programsByIndex, readRecords,
  record, report, selected,
} from "./tierlib.mjs";
import * as budget from "./budget.mjs";
import { dealClasses, runClasses, workShare } from "./quotient.mjs";

const USAGE = "usage: node tier.mjs <fibers> <statements> <ops> " +
  "[workers] [nodeCap] [main|clock] [--shard k/n] [--out FILE]\n" +
  "  [--budget SECONDS] [--no-quotient]\n" +
  "  fibers, statements, workers and nodeCap are positive integers, ops " +
  "a non-negative integer;\n  the options need all six positional " +
  "arguments; in k/n, 0 <= k < n;\n  SECONDS is from 0 to 86400\n";

// The strings, not their coercion: Number("") is 0, and long digit
// strings round, so the value must be a safe integer too.
const natural = (s) => typeof s === "string" && /^[0-9]+$/.test(s) &&
  Number.isSafeInteger(Number(s));
const positive = (s) => natural(s) && Number(s) > 0;
const isOption = (s) => s.startsWith("--");
const OPTIONS = ["--shard", "--out", "--budget"];
const FLAG = "--no-quotient";
// The options in rest added to options, or null when any is malformed.
// The flag takes no value; each option and the flag may come once. A
// value that is itself an option means the value is missing.
const optionsOf = (rest, options = {}) => {
  const [name, value] = rest;
  if (rest.length === 0) return options;
  if (name in options) return null;
  if (name === FLAG) {
    return optionsOf(rest.slice(1), { ...options, [name]: true });
  }
  const bad = !OPTIONS.includes(name) || value === undefined ||
    value === "" || isOption(value);
  return bad ? null : optionsOf(rest.slice(2), { ...options, [name]: value });
};

// The positional arguments and the options after them, or null.
const splitArgs = (argv) => {
  const at = argv.findIndex(isOption);
  const positional = at < 0 ? argv : argv.slice(0, at);
  const rest = at < 0 ? [] : argv.slice(at);
  const counted = rest.length === 0 ? positional.length >= 3
    : positional.length === 6;
  if (!counted || positional.length > 6) return null;
  const options = optionsOf(rest);
  return options === null ? null : { positional, options };
};

const parseShard = (text) => {
  if (text === undefined) return WHOLE;
  const parts = /^([0-9]+)\/([0-9]+)$/.exec(text);
  if (parts === null || !natural(parts[1]) || !positive(parts[2])) {
    return null;
  }
  const shard = { k: Number(parts[1]), n: Number(parts[2]) };
  return shard.k < shard.n ? shard : null;
};

// The run's arguments, or null when any is malformed.
const parseArgs = (argv) => {
  const split = splitArgs(argv);
  if (split === null) return null;
  const [fibers, statements, ops, workers = `${availableParallelism()}`,
    cap = "2000000", tier = "main"] = split.positional;
  const shard = parseShard(split.options["--shard"]);
  const ok = positive(fibers) && positive(statements) && natural(ops) &&
    positive(workers) && positive(cap) &&
    (tier === "main" || tier === "clock") && shard !== null;
  if (!ok) return null;
  return { bounds: { fibers: Number(fibers),
    statements: Number(statements), ops: Number(ops) },
  count: Number(workers), cap: Number(cap), tier, shard,
  out: split.options["--out"] ?? null };
};

// parseArgs's result with quotient, false under the flag, and the budget
// in seconds (null without one), or null when any argument is malformed.
const parseRun = (argv) => {
  const args = parseArgs(argv);
  if (args === null) return null;
  const { options } = splitArgs(argv);
  const run = { ...args, quotient: !(FLAG in options), budget: null };
  const text = options["--budget"];
  if (text === undefined) return run;
  return budget.isBudget(text) ? { ...run, budget: Number(text) } : null;
};

// A worker searches each class dealt to it once and posts one message
// per class (quotient.mjs's workShare). Only the main thread writes.
const runShare = (job) => {
  const entries = [...selected(job.bounds, job.tier, job.shard,
    job.quotient)];
  const search = (index, program) => record(index, program, job.tier,
    job.cap);
  workShare(entries, job.indices, search, parentPort);
};

// Creates the record file if it is absent, before any work, so an empty
// shard leaves an empty file and an unwritable path fails at once.
// Returns why it cannot, or null.
const createOut = (file) => {
  try {
    appendFileSync(file, "");
    return null;
  } catch (cause) {
    return `${file}: ${cause.message}`;
  }
};

// The records already in the file, with a partial last line cut off.
const priorRecords = (args) => {
  if (args.out === null) return { records: [], error: null };
  // The indices this shard owns in this run's mode; a record of any other
  // is an error. A file of the other mode resumes if it holds none.
  const programs = programsByIndex(args.bounds, args.tier, args.shard,
    args.quotient);
  const expected = { tier: args.tier, cap: args.cap, programs };
  const read = readRecords(args.out, expected);
  if (read.error === null && read.cut !== null) {
    truncateSync(args.out, read.cut);
  }
  return read;
};

// The classes with a member left, dealt round-robin, each in one share.
const deal = (args, done) => dealClasses(selected(args.bounds, args.tier,
  args.shard, args.quotient), done, args.count);

const failWith = (message, code = 2) => {
  process.stderr.write(message);
  process.exitCode = code;
};
const shardText = ({ k, n }) => n === 1 ? "" : `, shard ${k}/${n}`;
const indexOf = (r) => r.index;
const sizeOf = (share) => share.length;
const sum = (a, b) => a + b;
const secondsSince = (start) => Math.round((Date.now() - start) / 1000);

// Appends each record as one line in one write. A progress line per 100.
const keeper = (out, records, left) => {
  const started = Date.now();
  let finished = 0;
  const keep = (r) => {
    if (out !== null) appendRecord(out, r);
    records.push(r);
    finished += 1;
    if (finished % 100 !== 0 && finished !== left) return;
    const secs = secondsSince(started);
    process.stderr.write(`${finished} of ${left} programs, ${secs} s\n`);
  };
  return keep;
};

// Real time, a real timer and real workers for runShares. begun, when
// main started, starts the budget's clock. A worker reads what it needs.
const depsFor = (args, records, begun, left) => ({
  budget: args.budget, start: begun, now: Date.now,
  timer: { set: setTimeout, clear: clearTimeout },
  spawn: budget.workerSpawner(new URL(import.meta.url), args),
  keep: keeper(args.out, records, left) });

// The run with its timing; the searches behind the records kept go to stderr.
const runAll = async (args, records, begun) => {
  const shares = deal(args, new Set(records.map(indexOf)));
  const left = shares.map(sizeOf).reduce(sum, 0);
  const started = Date.now();
  const deps = depsFor(args, records, begun, left);
  const withHow = (run) => {
    process.stderr.write(`searched ${run.searched} representatives for ` +
      `${run.programs} programs\n`);
    return { ...run, how: `${secondsSince(started)} s on ${shares.length} ` +
      `workers${shardText(args.shard)}` };
  };
  return withHow(await runClasses(deps, shares));
};

// Exit 3: stopped by the budget, with no report.
const stopWith = (run) => {
  const none = "no program finished within the budget\n";
  if (run.accepted === 0) process.stderr.write(none);
  console.log(budget.stoppedLines(run.unfinished).join("\n"));
  process.exitCode = 3;
};

const finish = (args, run, records) => {
  if (run.status === "error") return failWith(`${run.error}\n`, 1);
  if (run.status === "stopped") return stopWith(run);
  const { error, total } = combine(records);
  if (error !== null) return failWith(`${error}\n`);
  const header = { tier: args.tier, bounds: args.bounds, how: run.how };
  console.log(report(total, header).join("\n"));
  // Not process.exit: it would cut off stdout still draining into a pipe.
  process.exitCode = passes(total) ? 0 : 1;
  return undefined;
};

const main = async () => {
  // The budget's clock starts here, before the record file is read.
  const begun = Date.now();
  const args = parseRun(process.argv.slice(2));
  if (args === null) return failWith(USAGE);
  const unwritable = args.out === null ? null : createOut(args.out);
  if (unwritable !== null) return failWith(`${unwritable}\n`);
  const prior = priorRecords(args);
  if (prior.error !== null) return failWith(`${prior.error}\n`);
  if (prior.records.length > 0) {
    process.stderr.write(`resuming: ${prior.records.length} records ` +
      `in ${args.out}\n`);
  }
  const run = await runAll(args, prior.records, begun);
  return finish(args, run, prior.records);
};

if (isMainThread) await main();
else runShare(workerData);
