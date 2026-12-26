// quotient.check.mjs: the oracle of the tier's one search per class
// (de-13), sharing no logic with quotient.mjs; README.md ("Self-checks")
// gives its steps, scales and controls. Prints "quotient sound" and exits
// 0, or the first difference and exits 1.
//   node quotient.check.mjs quick|full [noEntryCheck|wrong-deadline]
import { createHash } from "node:crypto";
import * as model from "./model.mjs";
import { explore } from "./merged.mjs";
import { boundaries, predicates } from "./predicates.mjs";
import { limitsFor, record } from "./tierlib.mjs";
import { representativeOf } from "./quotient.mjs";
const CAP = 2_000_000;
const show = (value) => JSON.stringify(value);
const FIVE = ["run", "sleep", "call", "clock", "draw"];
const ownStraight = (p) => p.fibers.length === 1 &&
  p.fibers[0].body.every((stmt) => FIVE.includes(stmt.s));
// show leaves out a field whose value is undefined.
const dropBehaviour = (stmt) => ({ ...stmt, behaviour: undefined });
const keyOf = (p) => show(p.fibers[0].body.map(dropBehaviour));
// The straight-line programs at bounds grouped by key, in order of their
// first member (one without a run is a class of one), and the others.
const inventory = (bounds) => {
  const classes = new Map();
  const others = [];
  for (const [index, program] of [...model.programs(bounds)].entries()) {
    const key = ownStraight(program) ? keyOf(program) : null;
    if (key === null) others.push({ index, program });
    else classes.set(key, [...classes.get(key) ?? [], { index, program }]);
  }
  return { classes: [...classes.values()], others };
};
const RUN_OP = /^r[0-9]+$/;
const isRunIssue = (e) => e.t === "issue" && e.cmd.c === "run" &&
  RUN_OP.test(e.cmd.op);
const runOps = (history) => history.attempts.flatMap((a) => a.trace)
  .filter(isRunIssue).map((e) => e.cmd.op);
const witnessOf = ([id, { verdict, path }]) => ({ id, msg: verdict.msg, path });
const optionsFor = (program, mutant) =>
  ({ limits: limitsFor(program, "main"), mutant });
// One search: what a record holds, and how many runs were ever issued.
const searchOf = (program, mutant, cap = CAP) => {
  const tags = {};
  const issued = new Set();
  const onLeaf = (state) => {
    const history = model.history(state);
    for (const tag of boundaries(history)) tags[tag] = (tags[tag] ?? 0) + 1;
    for (const op of runOps(history)) issued.add(op);
  };
  const found = explore(program, optionsFor(program, mutant), cap, onLeaf);
  return { nodes: found.nodes, leaves: found.leaves, capped: found.capped,
    failures: [...found.failures].map(witnessOf), boundaries: tags,
    issued: issued.size };
};
// The fields a record holds; issued is not one.
const observed = (r) => show({ nodes: r.nodes, leaves: r.leaves,
  capped: r.capped, failures: r.failures, boundaries: r.boundaries });
const brief = (r) => `${r.nodes} nodes, ${r.leaves} leaves, capped ` +
  `${r.capped}, failing [${r.failures.map((f) => f.id)}]`;
const differ = (a, b) => `${brief(a)} against ${brief(b)}`;
const walk = (state, choice) =>
  state === null || !model.choices(state).includes(choice) ? null
    : model.step(state, choice);
// Step 3: the witness, replayed on its own program, fails its statement.
const replayProblem = (member, mutant, failure) => {
  const end = failure.path.reduce(walk, model.initial(member.program,
    optionsFor(member.program, mutant)));
  const what = `step 3: the ${failure.id} witness of program ${member.index}`;
  if (end === null) return `${what} takes a choice not offered`;
  if (model.choices(end).length > 0) return `${what} ends before a leaf`;
  const same = (p) => p.id === failure.id;
  const verdict = predicates.find(same)?.check(model.history(end));
  return verdict ? null : `${what} does not fail it`;
};
// Step 2 for one member of a class whose texts are texts.
const mappingProblem = (ctx, member, texts) => {
  const before = show(member.program);
  const rep = ctx.representativeOf(member.program);
  const at = `program ${member.index}`;
  if (show(member.program) !== before) return `step 2: ${at} was changed`;
  const [mine, theirs] = [member.program, rep].map(ctx.search);
  if (show(rep) !== before && observed(mine) !== observed(theirs)) {
    return `step 2: ${at} and its representative ${show(rep)} differ: ` +
      differ(mine, theirs);
  }
  return texts.has(show(rep)) ? null
    : `step 2: the representative of ${at} is not in its class`;
};
// The first item's problem, or null; no item after it is looked at.
const firstProblem = (list, problemOf) =>
  list.reduce((wrong, item) => wrong ?? problemOf(item), null);
const witnessIn = ([id, { msg, path }]) => ({ id, msg, path });
const isOk = (stmt) => stmt.s !== "run" || stmt.behaviour === "ok";
// Step 1: tierlib's record of the class's all-"ok" member, the record the
// tier copies, names that member, and every member's own search found
// what it holds. So a fault in record's making fails here too.
const sameProblem = (ctx, members, results) => {
  const own = members.find((m) => m.program.fibers[0].body.every(isOk));
  if (own === undefined) return `step 1: no all-"ok" member in a class`;
  const r = record(own.index, own.program, "main", CAP, ctx.mutant);
  const tier = { ...r, failures: Object.entries(r.failures).map(witnessIn) };
  const named = show([r.index, r.tier, r.cap, r.program]) ===
    show([own.index, "main", CAP, own.program]);
  if (!named) return `step 1: the tier's record of ${own.index} is ${show(r)}`;
  const odd = results.findIndex((it) => observed(it) !== observed(tier));
  return odd < 0 ? null : `step 1: program ${members[odd].index} and the ` +
    `tier's record of ${own.index} differ: ${differ(results[odd], tier)}`;
};
// Steps 1 to 3 on one class.
const classProblem = (ctx, members) => {
  const results = members.map((member) => ctx.search(member.program));
  const texts = new Set(members.map((member) => show(member.program)));
  const mapped = (member) => mappingProblem(ctx, member, texts);
  const replayed = ([k, f]) => replayProblem(members[k], ctx.mutant, f);
  const witnesses = results.flatMap((r, k) => r.failures.map((f) => [k, f]));
  ctx.witnesses += witnesses.length;
  return sameProblem(ctx, members, results) ??
    firstProblem(members, mapped) ?? firstProblem(witnesses, replayed);
};
// Step 2 off the straight line: the very object back, its text unchanged.
const aloneProblem = (ctx, { index, program }) => {
  const before = show(program);
  return ctx.representativeOf(program) === program && show(program) === before
    ? null : `step 2: representativeOf changed program ${index}`;
};
// Step 4: the classes and members compared, against the pinned floors.
const countProblem = (label, classes, [classFloor, memberFloor]) => {
  const count = classes.flat().length;
  console.log(`${label}: ${classes.length} classes, ${count} members compared`);
  return classes.length < classFloor || count < memberFloor
    ? `${label}: fewer than ${classFloor} classes or ${memberFloor} members`
    : null;
};
// Every straight-line class at bounds, then the other programs.
const checkBound = (ctx, b, pinned) => {
  const { classes, others } = inventory(b);
  const wrong = firstProblem(classes, (c) => classProblem(ctx, c)) ??
    firstProblem(others, (entry) => aloneProblem(ctx, entry));
  const label = `${b.fibers}-${b.statements}-${b.ops}`;
  console.log(`${label}: ${others.length} other programs checked by step 2`);
  return wrong ?? countProblem(label, classes, pinned);
};
// full: classes of exactly three statements with a run, by the SHA-256
// of seed and key: PICK.classes fitting PICK.nodes, every member; three
// with three runs all issued within PICK.probe, their 7 one-behaviour
// members; and (ruling R1) every member of the no-deadline three-run one.
// floors: 24 classes, 20 * 7 + 3 * 7 + 343 members (a class has 7 or more).
const THREE = { fibers: 1, statements: 3, ops: 3 };
const PICK = { seed: 13, classes: 20, nodes: 1e5, allIssued: 3, probe: 1e5,
  whole: 343, uniform: 7, floors: [24, 504] };
const ranked = (members) => ({ members, rank: createHash("sha256")
  .update(`${PICK.seed} ${keyOf(members[0].program)}`).digest("hex") });
const byRank = (a, b) => a.rank < b.rank ? -1 : 1;
const membersOf = (pick) => pick.members;
const shuffled = (list) => list.map(ranked).sort(byRank).map(membersOf);
const bodyOf = (members) => members[0].program.fibers[0].body;
// Exactly three statements, and a run, so more than one member.
const inPool = (members) => bodyOf(members).length === 3 && members.length > 1;
const isRun = (stmt) => stmt.s === "run";
const runsIn = (members) => bodyOf(members).filter(isRun).length;
const freeRun = (stmt) => isRun(stmt) && !("deadline" in stmt);
const isNoDeadline = (members) => bodyOf(members).every(freeRun);
// The first want classes whose first member fits capOf and passes keep.
const pickFrom = (ctx, pool, want, capOf, keep = () => true) => {
  const picked = [];
  for (const members of pool) {
    if (picked.length === want) break;
    const found = searchOf(members[0].program, ctx.mutant, capOf(members));
    if (found.capped || !keep(found)) continue;
    ctx.remember(members[0].program, found);
    picked.push({ members, found, total: members.length });
  }
  return picked;
};
const uniform = ({ program }) => new Set(program.fibers[0].body
  .filter(isRun).map((stmt) => stmt.behaviour)).size === 1;
const sampled = (pick) => ({ ...pick, members: pick.members.filter(uniform) });
const allIssued = (found) => found.issued === 3;
const cheap = (members) => Math.floor(PICK.nodes / members.length);
const pickLine = ({ members, found, total }) => `1-3-3 ${keyOf(members[0]
  .program)}: ${members.length} of ${total} members, ${runsIn(members)} ` +
  `runs, ${found.issued} issued, ${found.nodes} nodes`;
// Step 4 at three statements; disjoint classes hold distinct members. The
// floors and ruled imply that 20 cheap and 3 sampled classes were compared.
const shortfall = (chosen, three, whole) => {
  const classes = chosen.map(membersOf);
  const ruled = whole.length === 1 && whole[0].members.length === PICK.whole &&
    three.every((pick) => pick.members.length === PICK.uniform);
  return new Set(classes).size < classes.length ? "1-3-3: a class twice"
    : countProblem("1-3-3", classes, PICK.floors) ?? (ruled ? null
      : `1-3-3: not one no-deadline class of ${PICK.whole} all issued, ` +
        "or a sampled class without its 7 one-behaviour members");
};
// The whole class first and out of the seeded pool, so no class is
// picked twice; then cheap classes whole, then all-issued ones sampled.
const selection = (ctx) => {
  const pool = shuffled(inventory(THREE).classes.filter(inPool));
  const whole = pickFrom(ctx, pool.filter(isNoDeadline), 2, () => CAP,
    allIssued);
  const isOther = (members) => !whole.some((p) => p.members === members);
  const any = pickFrom(ctx, pool.filter(isOther), PICK.classes, cheap);
  const isFresh = (members) => runsIn(members) === 3 && isOther(members) &&
    !any.some((p) => p.members === members);
  const three = pickFrom(ctx, pool.filter(isFresh), PICK.allIssued,
    () => PICK.probe, allIssued).map(sampled);
  const chosen = [...any, ...three, ...whole];
  console.log(chosen.map(pickLine).join("\n"));
  return shortfall(chosen, three, whole) ??
    firstProblem(chosen, (p) => classProblem(ctx, p.members));
};
// Each mode's bounds and its pinned counts of classes and members.
const MODES = {
  quick: { bounds: { fibers: 1, statements: 2, ops: 1 }, pinned: [52, 142] },
  full: { bounds: { fibers: 2, statements: 2, ops: 2 }, pinned: [133, 871] },
};
// The control wrong-deadline: the real mapping, with every deadline 1.
const deadlineOne = (stmt) => isRun(stmt) ? { ...stmt, deadline: 1 } : stmt;
const wrongDeadline = (program) => {
  const rep = representativeOf(program);
  return rep === program ? rep : { ...rep, fibers: [{ ...rep.fibers[0],
    body: rep.fibers[0].body.map(deadlineOne) }] };
};
const CONTROLS = { noEntryCheck: "noEntryCheck", "wrong-deadline": null };
// One search per program text, and the control's model and mapping.
const contextFor = (control) => {
  const mutant = CONTROLS[control] ?? null;
  const done = new Map();
  const remember = (program, found) => done.set(show(program), found) && found;
  const search = (program) => done.get(show(program)) ??
    remember(program, searchOf(program, mutant));
  return { mutant, witnesses: 0, search, remember, representativeOf:
    control === "wrong-deadline" ? wrongDeadline : representativeOf };
};
const main = () => {
  const [name, control] = process.argv.slice(2);
  const mode = MODES[name];
  if (mode === undefined || !(control === undefined || control in CONTROLS)) {
    process.stderr.write("usage: see quotient.check.mjs's first lines\n");
    process.exitCode = 2;
    return;
  }
  const started = Date.now();
  const ctx = contextFor(control);
  const wrong = checkBound(ctx, mode.bounds, mode.pinned) ??
    (name === "full" ? selection(ctx) : null);
  const secs = Math.round((Date.now() - started) / 1000);
  console.log(`${ctx.witnesses} witnesses replayed, ${secs} s`);
  console.log(wrong === null ? "quotient sound" : `difference: ${wrong}`);
  process.exitCode = wrong === null ? 0 : 1;
};
main();
