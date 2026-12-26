// quotient.test.mjs: self-check of quotient.mjs and its use by tier.mjs
// and tierlib.mjs (de-13): class and shard rules, searches and records in
// both modes, resume, a budget stop in a class, the oracle's two controls
// (each must exit 1). Prints "all passed", or FAIL lines and exits 1.
import { spawnSync } from "node:child_process";
import { mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { fileURLToPath } from "node:url";
import * as model from "./model.mjs";
import { dealClasses, representativeOf, runClasses, searchShare, workShare }
  from "./quotient.mjs";
import { programsByIndex, record, selected } from "./tierlib.mjs";
const show = (value) => JSON.stringify(value);
const numeric = (a, b) => a - b;
let failures = 0;
const check = (ok, what) => {
  if (!ok) console.log(`FAIL ${what}`);
  failures += ok ? 0 : 1;
};
const run = (op, behaviour, deadline) =>
  ({ s: "run", op, behaviour, ...(deadline ? { deadline } : {}) });
const one = (...body) => ({ fibers: [{ id: "f0", daemon: false, body }] });
const SLEEP = { s: "sleep", op: "s1", ms: 2 };
const CALL = { s: "call", op: "c1", result: "terminal" };
// Each has a run not "ok", to show; the two fibers use only the 5 kinds.
const NEGATIVE = {
  "two fibers": { fibers: [
    { id: "f0", daemon: false, body: [run("r1", "honour"), { s: "clock" }] },
    { id: "f1", daemon: false, body: [SLEEP, { s: "draw" }] }] },
  await: one(run("r1", "terminal"), { s: "await", op: "r1" }),
  race: one(run("r1", "honour"), SLEEP, { s: "race", ops: ["r1", "s1"] }),
  uninterruptible: one({ s: "uninterruptible", body: [run("r1", "mapAbort")] }),
  ensuring: one({ s: "ensuring", body: [run("r1", "ignoreOk")],
    finalizer: [{ s: "draw" }] }),
};
const POSITIVE = one(run("r1", "honour", 1), SLEEP, run("r2", "mapAbort"),
  CALL, run("r3", "ignoreRetryable", 2), { s: "clock" }, { s: "draw" });
const POSITIVE_REP = one(run("r1", "ok", 1), SLEEP, run("r2", "ok"), CALL,
  run("r3", "ok", 2), { s: "clock" }, { s: "draw" });
const checkClassRule = () => {
  for (const [name, program] of Object.entries(NEGATIVE)) {
    const before = show(program);
    check(representativeOf(program) === program && show(program) === before,
      `${name}: representativeOf does not return the program itself`);
  }
  const before = show(POSITIVE);
  check(show(representativeOf(POSITIVE)) === show(POSITIVE_REP) &&
    show(POSITIVE) === before, "positive: wrong copy, or the input changed");
};
const B121 = { fibers: 1, statements: 2, ops: 1 };
const B111 = { fibers: 1, statements: 1, ops: 1 };
const indexOf = (entry) => entry.index;
const indicesIn = (bounds, shard, quotient) =>
  [...selected(bounds, "main", shard, quotient)].map(indexOf);
// The test's own class key: a straight-line body without behaviours.
const isFive = (stmt) => ["run", "sleep", "call", "clock", "draw"]
  .includes(stmt.s);
const unbehaved = (stmt) => ({ ...stmt, behaviour: undefined });
const keyOf = ({ program: p }) => p.fibers.length === 1 &&
  p.fibers[0].body.every(isFive) ? show(p.fibers[0].body.map(unbehaved))
  : show(p);
const classCount = (entries) => new Set(entries.map(keyOf)).size;
// The 4 shards partition the tier and each own class lies in one.
const checkPartition = (all) => {
  const shards = [0, 1, 2, 3].map((k) => indicesIn(B121, { k, n: 4 }, true));
  const pairsOf = (list, k) => list.map((index) => [index, k]);
  const shardOf = new Map(shards.flatMap(pairsOf));
  check(shards.flat().length === all.length && shardOf.size === all.length,
    "the shards do not partition the tier");
  const home = new Map(all.map((e) => [keyOf(e), shardOf.get(e.index)]));
  const split = all.filter((e) => home.get(keyOf(e)) !== shardOf.get(e.index));
  check(split.length === 0, `classes split: ${show(split.map(indexOf))}`);
};
// Member 19 goes with representative 1: shard 1, not 3, in both views.
// The clock tier is not reduced, though the main rule would move some.
const checkShardRule = () => {
  const all = [...selected(B121, "main")];
  checkPartition(all);
  const clock = [...selected(B121, "clock", { k: 0, n: 1 })];
  check(clock.every((e) => e.rep === e.index) && clock.some((e) =>
    all[e.index].rep % 4 !== e.index % 4), "clock tier: reduced");
  check(show(all[19].program) === show(one(run("r1", "terminal"))) &&
    all[19].rep === 1, `program 19: ${show(all[19])}`);
  for (const [quotient, mine, other] of [[true, 1, 3], [false, 3, 1]]) {
    const has = (k) => indicesIn(B121, { k, n: 4 }, quotient).includes(19) &&
      programsByIndex(B121, "main", { k, n: 4 }, quotient).has(19);
    check(has(mine) && !has(other), `${quotient}: 19 not in ${mine} alone`);
  }
};
const TIER = fileURLToPath(new URL("./tier.mjs", import.meta.url));
const CHECK = fileURLToPath(new URL("./quotient.check.mjs", import.meta.url));
const node = (file, args) => spawnSync(process.execPath, [file, ...args],
  { encoding: "utf8", timeout: 600_000 });
const SEARCHED = /searched (\d+) representatives for (\d+) programs/;
const searchedIn = (r) => (SEARCHED.exec(r.stderr) ?? []).slice(1).map(Number);
const norm = (out) => out.replace(/ leaves, \d+ s on \d+ workers/, "");
const lineIndex = (line) => JSON.parse(line).index;
const byIndex = (a, b) => lineIndex(a) - lineIndex(b);
const linesIn = (text) => text.split(/(?<=\n)/).filter(Boolean);
const isCapped = (line) => JSON.parse(line).capped;
const parsed = (line) => show(JSON.parse(line));
// 19's record is refused unowned (exit 2), kept owned (exit 3: budget 0).
const checkOwnership = (dir) => {
  const path = join(dir, "own");
  const r19 = record(19, one(run("r1", "terminal")), "main", 2_000_000);
  const exitAt = (k, flags) => {
    writeFileSync(path, show(r19) + "\n");
    return node(TIER, ["1", "2", "1", "1", "2000000", "main", "--shard",
      `${k}/4`, "--out", path, "--budget", "0", ...flags]).status;
  };
  for (const [flags, mine, other] of [[[], 1, 3], [["--no-quotient"], 3, 1]]) {
    check(exitAt(mine, flags) === 3 && exitAt(other, flags) === 2,
      `${flags}: a record of 19 is not owned by shard ${mine} alone`);
  }
};
// Each 1-1-1 program's own record, straight from the generator: no copy.
const directly = (cap, mutant = null) => [...model.programs(B111)]
  .map((p, index) => show(record(index, p, "main", cap, mutant)));
// Both modes at 1-1-1, cap 100: each record the program's own, the same
// report, and one search per class, or per program, in tier.mjs's workers.
const checkModes = (dir) => {
  const args = ["1", "1", "1", "2", "100", "main", "--out"];
  const reduced = node(TIER, [...args, join(dir, "q")]);
  const plain = node(TIER, [...args, join(dir, "p"), "--no-quotient"]);
  const [q, p] = ["q", "p"].map((f) => linesIn(readFileSync(join(dir, f),
    "utf8")).sort(byIndex));
  const own = directly(100);
  check(q.some(isCapped) && show(q.map(parsed)) === show(own) &&
    norm(reduced.stdout) === norm(plain.stdout), "reduced: records differ");
  check(show(p.map(parsed)) === show(own), "--no-quotient: records differ");
  const classes = classCount([...selected(B111, "main")]);
  check(show(searchedIn(reduced)) === show([classes, own.length]) &&
    show(searchedIn(plain)) === show([own.length, own.length]) &&
    classes < own.length, `searched: ${reduced.stderr} / ${plain.stderr}`);
  return q;
};
// In the first class with members, the two after its first are dropped.
const resumeCase = (lines) => {
  const all = [...selected(B111, "main")].filter((e) => e.rep !== e.index);
  const dropped = all.filter((e) => e.rep === all[0].rep).slice(1, 3)
    .map(indexOf);
  const kept = lines.filter((l) => !dropped.includes(lineIndex(l)));
  return { kept: kept.join(""), dropped };
};
// One search, and the two members appended after the file's bytes.
const checkResume = (dir, lines) => {
  const path = join(dir, "resume");
  const { kept, dropped } = resumeCase(lines);
  writeFileSync(path, kept);
  const r = node(TIER, ["1", "1", "1", "2", "100", "main", "--out", path]);
  const after = readFileSync(path, "utf8");
  const added = linesIn(after.slice(kept.length)).map(lineIndex);
  check(r.status === 1 && after.startsWith(kept) && show(searchedIn(r)) ===
    "[1,2]" && show(added.sort(numeric)) === show(dropped),
  `resume ${r.stderr}`);
};
// The classes with more than one member, in index order.
const bigClasses = (entries) => {
  const membersOf = (rep) => entries.filter((e) => e.rep === rep).map(indexOf);
  return [...new Set(entries.map((e) => e.rep))].map(membersOf)
    .filter((members) => members.length > 1);
};
// The first two classes of more than one member at 1-2-1 as one share,
// and workShare's messages for it, from a fake search, on a fake port.
const stopCase = () => {
  const entries = [...selected(B121, "main")];
  const [first, second = []] = bigClasses(entries);
  const posted = [];
  const port = { postMessage: (message) => posted.push(message) };
  const share = [...first, ...second];
  workShare(entries, share, (rep) => ({ index: rep }), port);
  return { first, second, share, posted };
};
// A fake worker and timer: f.deps for runClasses, then f.on and f.fire.
const fakeRun = () => {
  const f = { kept: [], fire: null, on: null };
  const spawn = (_, on) => Object.assign(f, { on }) &&
    { terminate: () => on.exit(1) };
  const set = (fire) => (f.fire = fire);
  f.deps = { budget: 60, start: 0, now: () => 0, spawn,
    timer: { set, clear: () => null }, keep: (r) => f.kept.push(r.index) };
  return f;
};
// workShare's messages, handed to runClasses as workerSpawner does: the
// timer fires after the first, the second comes late. Neither is split.
const checkStop = async () => {
  const { first, second, share, posted } = stopCase();
  const f = fakeRun();
  const running = runClasses(f.deps, [share]);
  f.on.record(posted[0].record);
  f.fire();
  f.on.record(posted[1].record);
  const r = await running;
  check(second.length > 0 && r.status === "stopped" &&
    show(f.kept) === show(first) && r.searched === 1 &&
    show(r.unfinished) === show(second.sort(numeric)) &&
    r.programs === first.length, `stop: ${show(r)}, ${show(f.kept)}`);
};
// In process, under a mutant that fails statements and a cap some reach:
// the records written and the searches (a count of 1 or more is truthy).
const MUTANT = "dropUnstarted";
const writtenIn = (quotient) => {
  const entries = [...selected(B111, "main", undefined, quotient)];
  const out = { lines: [], searches: 0 };
  const search = (index, program) => (out.searches += 1) &&
    record(index, program, "main", 40, MUTANT);
  const post = (records) => out.lines.push(...records.map(show));
  const searchIn = (share) => searchShare(entries, share, search, post);
  dealClasses(entries, new Set(), 3).forEach(searchIn);
  return { ...out, lines: out.lines.sort(byIndex) };
};
const fails = (line) => Object.keys(JSON.parse(line).failures).length > 0;
// Each mode's records equal the programs' own searches, msg and path
// included; one search per class, or per program without the quotient.
const checkMutant = () => {
  const own = directly(40, MUTANT);
  const classes = classCount([...selected(B111, "main")]);
  const [q, p] = [writtenIn(true), writtenIn(false)];
  check(own.some(fails) && own.some(isCapped) &&
    show(q.lines) === show(own) && show(p.lines) === show(own),
  `${MUTANT}: records differ from own searches, or none fails or caps`);
  check(q.searches === classes && p.searches === own.length &&
    classes < own.length, `${MUTANT}: ${q.searches}, ${p.searches} searches`);
};
const checkControls = () => {
  for (const [control, step] of [["noEntryCheck", 1], ["wrong-deadline", 2]]) {
    const r = node(CHECK, ["quick", control]);
    check(r.status === 1 && r.stdout.includes(`difference: step ${step}:`),
      `control ${control}: exit ${r.status}, ${r.stdout}`);
    console.log(`control ${control}: ${r.stdout.trim().split("\n").at(-1)}`);
  }
};
const main = async () => {
  checkClassRule();
  checkShardRule();
  await checkStop();
  checkMutant();
  checkControls();
  const dir = mkdtempSync(join(tmpdir(), "quotient-test-"));
  try {
    checkOwnership(dir);
    checkResume(dir, checkModes(dir));
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
  console.log(failures === 0 ? "all passed" : `${failures} failed`);
  process.exitCode = failures === 0 ? 0 : 1;
};
await main();
