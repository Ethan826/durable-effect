// tier.test.mjs: self-check of tierlib.mjs, the library under tier.mjs
// and tier-merge.mjs. In process, with no workers and no child
// processes, at 1 fiber, 2 statements, 1 operation, main tier. Every
// record is computed once (about 3 minutes) and reused by every check:
// shards partition the tier; the report depends only on the set of
// records, not their order or how they were split into shards; a record
// file cut partway through a line resumes to the same report; records
// from another tier or cap, node counts past the cap, bytes that are not
// UTF-8, an unreadable path, a duplicate index and a missing index are
// caught. Prints "all passed" and exits 0, or a FAIL line and exits 1.
import {
  mkdtempSync, readFileSync, rmSync, truncateSync, writeFileSync,
} from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import {
  WHOLE, appendRecord, combine, missing, programsByIndex, readRecords,
  record, report, selected,
} from "./tierlib.mjs";

const bounds = { fibers: 1, statements: 2, ops: 1 };
const tier = "main";
const cap = 2_000_000;
const header = { tier, bounds, how: "self-check" };
const show = (value) => JSON.stringify(value);

let failures = 0;
const check = (ok, what) => {
  if (ok) return;
  console.log(`FAIL ${what}`);
  failures += 1;
};

const indexOf = (entry) => entry.index;
const numeric = (a, b) => a - b;
// The plain rule (--no-quotient); quotient.test.mjs checks the other.
const indicesOf = (shard) => [...selected(bounds, tier, shard, false)]
  .map(indexOf);

// The report's lines as one string, or the error combine gave.
const reportOf = (records) => {
  const { error, total } = combine(records);
  return error ?? report(total, header).join("\n");
};

const recordOf = ({ index, program }) => record(index, program, tier, cap);

const checkShards = () => {
  const all = indicesOf(WHOLE);
  const together = [];
  for (let k = 0; k < 3; k += 1) {
    const part = indicesOf({ k, n: 3 });
    const inShard = (index) => index % 3 === k;
    check(part.every(inShard), `shard ${k}/3 has an index not in it`);
    check(show(part) === show(all.filter(inShard)),
      `shard ${k}/3 is not every index congruent to ${k}`);
    for (const index of part) together.push(index);
  }
  check(show(together.sort(numeric)) === show(all),
    "the three shards together are not the tier, each index once");
};

// Each shard's records, computed apart from the others, then combined.
const keyed = (r) => [r.index, r];

const checkReports = (records, want) => {
  const byIndex = new Map(records.map(keyed));
  const lookUp = (entry) => byIndex.get(entry.index);
  const sharded = [];
  for (let k = 0; k < 3; k += 1) {
    for (const entry of selected(bounds, tier, { k, n: 3 })) {
      sharded.push(lookUp(entry));
    }
  }
  check(reportOf(sharded) === want, "shards give a different report");
  check(reportOf([...records].reverse()) === want,
    "records in reverse order give a different report");
};

const checkTotals = (records, want) => {
  const { total } = combine(records);
  check(total.programs === 261, `${total.programs} programs, not 261`);
  check(total.nodes === 203_293, `${total.nodes} nodes, not 203293`);
  check(want.endsWith("TIER PASSES"), "the tier does not pass");
};

const expected = () => ({ tier, cap, programs: programsByIndex(bounds,
  tier) });

// Cuts the file after half its lines and half the next line.
const cutHalfway = (file) => {
  const lines = readFileSync(file, "utf8").split("\n");
  const half = Math.floor((lines.length - 1) / 2);
  const kept = lines.slice(0, half).join("\n") + "\n";
  const next = lines[half];
  writeFileSync(file, kept + next.slice(0, Math.floor(next.length / 2)));
  return { half, length: Buffer.byteLength(kept) };
};

const checkResume = (file, records, want) => {
  for (const r of records) appendRecord(file, r);
  const whole = readRecords(file, expected());
  check(whole.error === null && whole.cut === null &&
    reportOf(whole.records) === want, "a whole file reads back changed");
  const { half, length } = cutHalfway(file);
  const read = readRecords(file, expected());
  check(read.error === null, `a partial line is an error: ${read.error}`);
  check(read.records.length === half && read.cut === length,
    "readRecords does not drop exactly the partial line");
  check(reportOf([...read.records, ...records.slice(half)]) === want,
    "the records before the cut plus the rest give a different report");
  truncateSync(file, read.cut);
  for (const r of records.slice(half)) appendRecord(file, r);
  const resumed = readRecords(file, expected());
  check(resumed.error === null && resumed.cut === null &&
    reportOf(resumed.records) === want,
  "a file cut, truncated and appended to gives a different report");
};

const rejects = (file, bad, what) => {
  writeFileSync(file, "");
  appendRecord(file, bad);
  check(readRecords(file, expected()).error !== null,
    `a record with ${what} is accepted`);
};

// Fields a record file must not carry: each makes the line malformed.
const BAD_FIELDS = [
  ["failures", { S1: null }], ["failures", { S1: { msg: 1, path: [] } }],
  ["failures", { S1: { msg: "m", path: "p" } }],
  ["boundaries", { tag: "invalid" }], ["boundaries", { tag: -1 }],
  ["cap", 0], ["tier", "other"], ["nodes", 1.5], ["capped", "no"],
];

// Counts a record's own cap rules out: over it, or capped short of it.
const BAD_COUNTS = [
  { nodes: cap + 1, capped: false }, { nodes: cap + 1, capped: true },
  { nodes: cap - 1, capped: true },
];

const accepts = (file, r, what) => {
  writeFileSync(file, show(r) + "\n");
  const read = readRecords(file, expected());
  check(read.error === null && read.records.length === 1,
    `a record ${what} is rejected: ${read.error}`);
};

const checkCounts = (file, first) => {
  for (const counts of BAD_COUNTS) {
    rejects(file, { ...first, ...counts }, show(counts));
  }
  accepts(file, { ...first, nodes: cap, capped: false }, "ending at cap");
  accepts(file, { ...first, nodes: cap, capped: true }, "capped at cap");
};

// A line with a raw 0xff byte in a boundary tag: an error when the line
// is whole; in a cut-off tail, dropped with the cut where it starts.
const checkBytes = (file, first) => {
  const line = Buffer.from(show({ ...first, boundaries: { "#": 1 } }));
  line[line.lastIndexOf("#")] = 0xff;
  const good = Buffer.from(show(first) + "\n");
  // Alone, so the error is not that of a second record for one index.
  writeFileSync(file, Buffer.concat([line, Buffer.from("\n")]));
  check(readRecords(file, expected()).error !== null,
    "a whole line that is not UTF-8 is accepted");
  writeFileSync(file, Buffer.concat([good, line]));
  const tail = readRecords(file, expected());
  check(tail.error === null && tail.records.length === 1 &&
    tail.cut === good.length,
  `a cut-off tail that is not UTF-8 is mishandled: ${tail.error}`);
};

// A path that is a directory or names no file is an error, not empty.
const checkUnreadable = (dir) => {
  check(readRecords(dir, expected()).error !== null,
    "a directory reads as a record file");
  check(readRecords(join(dir, "none.jsonl"), expected()).error !== null,
    "a file that does not exist reads as a record file");
};

const checkRejects = (file, records) => {
  const [first, second] = records;
  rejects(file, { ...first, tier: "clock" }, "another tier");
  rejects(file, { ...first, cap: cap + 1 }, "another cap");
  rejects(file, { ...first, program: second.program }, "another program");
  rejects(file, { ...first, index: 1_000_000 }, "an index not selected");
  writeFileSync(file, "{not json\n" + show(first) + "\n");
  check(readRecords(file, expected()).error !== null,
    "a malformed whole line is accepted");
  for (const [field, value] of BAD_FIELDS) {
    rejects(file, { ...first, [field]: value }, `${field} ${show(value)}`);
  }
  writeFileSync(file, show({ ...first, index: 1_000_000 }) + "\n");
  const loose = readRecords(file, { ...expected(), anyIndex: true });
  check(loose.error === null && loose.records.length === 1,
    "anyIndex rejects an index outside the tier");
  checkCounts(file, first);
  checkBytes(file, first);
};

const checkFiles = (records, want) => {
  let dir;
  try {
    dir = mkdtempSync(join(tmpdir(), "tier-test-"));
  } catch (error) {
    console.log(`skipped the record-file checks: ${error.message}`);
    return;
  }
  try {
    const file = join(dir, "records.jsonl");
    checkResume(file, records, want);
    checkRejects(file, records);
    checkUnreadable(dir);
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
};

const checkCombineAndMissing = (records) => {
  check(combine([...records, records[3]]).error !== null,
    "combine accepts a duplicate index");
  const gone = records[5].index;
  const isGone = (r) => r.index === gone;
  const isKept = (r) => !isGone(r);
  const short = missing(records.filter(isKept), bounds, tier);
  check(show(short.missing) === show([gone]) &&
    short.unexpected.length === 0, `missing does not name ${gone} alone`);
  const extra = { ...records[0], index: 1_000_000 };
  const over = missing([...records, extra], bounds, tier);
  check(over.missing.length === 0 &&
    show(over.unexpected) === show([1_000_000]),
  "missing does not name an index the tier does not have");
};

const main = () => {
  checkShards();
  const started = Date.now();
  const records = [...selected(bounds, tier)].map(recordOf);
  const secs = Math.round((Date.now() - started) / 1000);
  console.log(`${records.length} records in ${secs} s`);
  const want = reportOf(records);
  checkTotals(records, want);
  checkReports(records, want);
  checkFiles(records, want);
  checkCombineAndMissing(records);
  console.log(failures === 0 ? "all passed" : `${failures} failed`);
  process.exitCode = failures === 0 ? 0 : 1;
};

main();
