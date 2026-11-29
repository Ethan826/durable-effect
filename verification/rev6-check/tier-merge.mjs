// tier-merge.mjs: combines the record files of tier.mjs runs (one per
// shard, say) into the report tier.mjs prints for the whole tier, with
// "merged from N files" in place of the timing (tierlib.mjs).
//
//   node tier-merge.mjs --bounds <fibers> <statements> <ops>
//     --tier main|clock [FILE...]
//
// Every file must be readable, and every line of it a whole record of
// this tier (for the generator's program, where the index is in the
// tier), all with one node cap and no index twice; otherwise it exits 2,
// as it does on bad arguments. Before the verdict it names every program
// of the tier that no file has and every record outside the tier. The
// verdict is "TIER FAILS" on any failure or program over the cap, else
// "TIER INCOMPLETE" on any missing or unexpected index, else "TIER
// PASSES". Exits 1 unless it passes, and 0 then. With no files every
// program is missing.
import {
  combine, missing, passes, programsByIndex, readRecords, report,
} from "./tierlib.mjs";

const USAGE = "usage: node tier-merge.mjs --bounds <fibers> <statements> " +
  "<ops> --tier main|clock [FILE...]\n  fibers and statements are " +
  "positive integers, ops a non-negative integer\n";

const natural = (s) => typeof s === "string" && /^[0-9]+$/.test(s) &&
  Number.isSafeInteger(Number(s));
const positive = (s) => natural(s) && Number(s) > 0;

// The options and files in any order; null when malformed.
const splitArgs = (argv) => {
  const out = { bounds: null, tier: null, files: [] };
  for (let i = 0; i < argv.length; i += 1) {
    if (argv[i] === "--bounds" && out.bounds === null) {
      out.bounds = argv.slice(i + 1, i + 4);
      i += 3;
    } else if (argv[i] === "--tier" && out.tier === null) {
      out.tier = argv[i + 1];
      i += 1;
    } else if (argv[i].startsWith("--")) return null;
    else out.files.push(argv[i]);
  }
  return out;
};

const parseArgs = (argv) => {
  const split = splitArgs(argv);
  if (split === null || split.bounds === null) return null;
  const [fibers, statements, ops] = split.bounds;
  const ok = positive(fibers) && positive(statements) && natural(ops) &&
    (split.tier === "main" || split.tier === "clock");
  if (!ok) return null;
  return { bounds: { fibers: Number(fibers),
    statements: Number(statements), ops: Number(ops) },
  tier: split.tier, files: split.files };
};

// Every file's records; error names the first problem, else is null.
const readAll = (args) => {
  const programs = programsByIndex(args.bounds, args.tier);
  // anyIndex: an index outside the tier is reported as unexpected below.
  const expected = { tier: args.tier, cap: undefined, programs,
    anyIndex: true };
  const records = [];
  for (const file of args.files) {
    // A missing, unreadable or malformed file is an error here.
    const read = readRecords(file, expected);
    if (read.error !== null) return { records, error: read.error };
    if (read.cut !== null) {
      return { records, error: `${file}: the last line is cut short` };
    }
    // One at a time: spreading a file's records into push could pass
    // more arguments than a call takes.
    for (const r of read.records) records.push(r);
  }
  return { records, error: null };
};

const capOf = (r) => r.cap;

const oneCap = (records) => {
  const caps = [...new Set(records.map(capOf))];
  return caps.length <= 1 ? null
    : `records with different node caps: ${caps.join(", ")}`;
};

// Increasing indices as runs: 0-3, 7, 9-12.
const ranges = (indices) => {
  const runs = [];
  for (const index of indices) {
    const last = runs.at(-1);
    if (last !== undefined && last[1] === index - 1) last[1] = index;
    else runs.push([index, index]);
  }
  const runText = ([a, b]) => a === b ? `${a}` : `${a}-${b}`;
  return runs.map(runText).join(", ");
};

const gapLines = ({ missing: absent, unexpected }) => [
  ...(absent.length > 0
    ? [`missing ${absent.length} programs: ${ranges(absent)}`] : []),
  ...(unexpected.length > 0
    ? [`unexpected ${unexpected.length} records: ${ranges(unexpected)}`]
    : []),
];

const failWith = (message) => {
  process.stderr.write(message);
  process.exitCode = 2;
};

const main = () => {
  const args = parseArgs(process.argv.slice(2));
  if (args === null) return failWith(USAGE);
  const { records, error } = readAll(args);
  const problem = error ?? oneCap(records) ?? combine(records).error;
  if (problem !== null) return failWith(`${problem}\n`);
  const { total } = combine(records);
  const how = `merged from ${args.files.length} files`;
  const header = { tier: args.tier, bounds: args.bounds, how };
  const gaps = gapLines(missing(records, args.bounds, args.tier));
  // The gaps go before the verdict, which must not read "PASSES" then.
  const lines = report(total, header);
  const verdict = lines.pop();
  const complete = gaps.length === 0;
  lines.push(...gaps, passes(total) && !complete ? "TIER INCOMPLETE"
    : verdict);
  console.log(lines.join("\n"));
  // Not process.exit: it would cut off stdout still draining into a pipe.
  process.exitCode = passes(total) && complete ? 0 : 1;
  return undefined;
};

main();
