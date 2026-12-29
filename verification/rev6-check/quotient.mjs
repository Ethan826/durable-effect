// quotient.mjs: the tier searches one program per class of programs
// that differ only in a field no search reads (de-13). A straight-line
// program has one fiber whose whole body is run, sleep, call, clock and
// draw statements. Its root finishes the body in one synchronous turn
// and releases its runs before any closure can start, so no closure
// runs normally and a run's behaviour is never read. Its class is every
// program equal to it but for the runs' behaviours; the representative
// is the member whose runs all behave "ok". Any other program is a class
// of its own. README.md ("Running the tier") gives the argument, and
// quotient.check.mjs checks it without this module's logic.
//
// numbered gives each program its representative's index, rep; the
// tier's shard rule keeps rep k modulo n, so a class is never split
// across shards. dealClasses keeps a class in one worker's share,
// searchShare searches a class once and posts every member's record in
// one message (workShare adds the count of searches), and runClasses
// accepts that message's records in one callback, so budget.mjs's timer
// cannot fall between them.
import { runShares } from "./budget.mjs";

const show = (value) => JSON.stringify(value);
const PLAIN = new Set(["run", "sleep", "call", "clock", "draw"]);
// None of the five kinds has a body, so the top level is the whole body.
const isPlain = (stmt) => PLAIN.has(stmt.s);

/** True when the program has one fiber and only run, sleep, call, clock
 * and draw statements. */
export const isStraightLine = (program) =>
  program.fibers.length === 1 && program.fibers[0].body.every(isPlain);

// The spread keeps the key order, so the text matches the generator's.
const asOk = (stmt) => stmt.s === "run" ? { ...stmt, behaviour: "ok" }
  : stmt;

/** A straight-line program's copy with every run's behaviour "ok"; any
 * other program itself. The argument is never changed. */
export const representativeOf = (program) => {
  if (!isStraightLine(program)) return program;
  const [fiber] = program.fibers;
  return { ...program, fibers: [{ ...fiber, body: fiber.body.map(asOk) }] };
};

const isOwnRepresentative = (program) => isStraightLine(program) &&
  show(representativeOf(program)) === show(program);

// The index of each program that is its own representative, by its text.
const ownIndices = (programs) => {
  const own = new Map();
  let index = -1;
  for (const program of programs()) {
    index += 1;
    if (isOwnRepresentative(program)) own.set(show(program), index);
  }
  return own;
};

// Without the quotient: the generator's programs as they come, each its
// own class, so representativeOf is never called on them.
const plainNumbered = function* (programs) {
  let index = -1;
  for (const program of programs()) {
    index += 1;
    yield { index, program, rep: index };
  }
};

/** Yields { index, program, rep } for each program of programs(), where
 * rep is its representative's index; without quotient, rep is index and
 * no program is passed to representativeOf. */
export const numbered = function* (programs, quotient = true) {
  if (!quotient) return yield* plainNumbered(programs);
  const own = ownIndices(programs);
  let index = -1;
  for (const program of programs()) {
    index += 1;
    const key = isStraightLine(program) ? show(representativeOf(program))
      : null;
    // A representative outside the list leaves the program on its own.
    yield { index, program, rep: own.get(key) ?? index };
  }
};

// The indices without a record, grouped by class, in order of their
// first such member.
const classesLeft = (entries, done) => {
  const classes = new Map();
  for (const { index, rep } of entries) {
    if (done.has(index)) continue;
    const members = classes.get(rep);
    if (members === undefined) classes.set(rep, [index]);
    else members.push(index);
  }
  return [...classes.values()];
};

const emptyShare = () => [];

/** The shares of count workers: the indices of entries not in done,
 * each class whole in one share, classes dealt round-robin. One share
 * per worker that gets work, and none when nothing is left. */
export const dealClasses = (entries, done, count) => {
  const todo = classesLeft(entries, done);
  const shares = Array.from({ length: Math.min(count, todo.length) },
    emptyShare);
  for (let position = 0; position < todo.length; position += 1) {
    const share = shares[position % shares.length];
    for (const index of todo[position]) share.push(index);
  }
  return shares;
};

const entryPair = (entry) => [entry.index, entry];

// The representative's record with the member's own index and program,
// both keys in the record's own order.
const copyFor = (found) => (member) => ({ ...found, index: member.index,
  program: JSON.parse(show(member.program)) });

// The entries of indices, grouped by their representative's index.
const classesOf = (byIndex, indices) => {
  const classes = new Map();
  for (const index of indices) {
    const member = byIndex.get(index);
    classes.set(member.rep, [...classes.get(member.rep) ?? [], member]);
  }
  return classes;
};

/** Worker side: for each class among indices, calls search(rep,
 * program) once on its representative and post(records) once, with a
 * record for each member in indices. entries must hold every member's
 * and representative's entry. */
export const searchShare = (entries, indices, search, post) => {
  const byIndex = new Map(entries.map(entryPair));
  for (const [rep, members] of classesOf(byIndex, indices)) {
    const found = search(rep, byIndex.get(rep).program);
    post(members.map(copyFor(found)));
  }
};

/** tier.mjs's worker: searchShare, posting each class to port as
 * { record: { searched, records } }, searched counting the calls of
 * search since the last post, then { done: true }. */
export const workShare = (entries, indices, search, port) => {
  const calls = { since: 0 };
  const counted = (rep, program) => {
    calls.since += 1;
    return search(rep, program);
  };
  const post = (records) => {
    port.postMessage({ record: { searched: calls.since, records } });
    calls.since = 0;
  };
  searchShare(entries, indices, counted, post);
  port.postMessage({ done: true });
};

// Every record of one class message, in one callback. Its searches count
// when its records were kept, not when the run had ended.
const acceptClass = (on, tally) => ({ searched, records }) => {
  const before = tally.programs;
  for (const r of records) on.record(r);
  if (tally.programs > before) tally.searched += searched;
};

/** budget.mjs's runShares for workers that post one message per class
 * (workShare). Resolves to runShares's result with searched, the
 * searches behind the records kept, and programs, the records kept. */
export const runClasses = async (deps, shares) => {
  const tally = { searched: 0, programs: 0 };
  const keep = (r) => {
    tally.programs += 1;
    deps.keep(r);
  };
  const spawn = (share, on) =>
    deps.spawn(share, { ...on, record: acceptClass(on, tally) });
  const run = await runShares({ ...deps, keep, spawn }, shares);
  return { ...run, ...tally };
};
