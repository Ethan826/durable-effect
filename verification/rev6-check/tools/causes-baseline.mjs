// Records the baseline of causes.check.mjs (task de-19) from today's
// model: every fixed path of causes.corpus.mjs, WALKS seeded random walks
// on each walked program (distinct paths kept once), and the forced
// mismatch. Writes fixtures/causes-baseline.json with the seed and the
// commit. An existing baseline is never overwritten: it must come from
// the model before the change. Once it exists, the tool instead rewrites
// the `history` field of each fixtures/issue55/*.json from today's model,
// replaying the file's own program and path under readings [0] (its
// README), and changes nothing else in the file.
//   node verification/rev6-check/tools/causes-baseline.mjs
import { existsSync, readFileSync, readdirSync, statSync, writeFileSync }
  from "node:fs";
import { dirname, join, resolve } from "node:path";
import { fileURLToPath } from "node:url";
import * as M from "../model.mjs";
import * as C from "../causes.corpus.mjs";

const HERE = dirname(fileURLToPath(import.meta.url));
const OUT = join(HERE, "..", "fixtures", "causes-baseline.json");
const ROOT = join(HERE, "..", "..", "..");

// The commit HEAD names, read from the worktree's git files (git itself
// is not run). A ref is looked up loose, then in packed-refs. `.git` is
// a directory in a standard clone, and a `gitdir:` file in a worktree.
const gitDirOf = (root) => {
  const dotGit = join(root, ".git");
  if (statSync(dotGit).isDirectory()) return dotGit;
  const text = readFileSync(dotGit, "utf8").trim();
  return text.startsWith("gitdir:")
    ? resolve(root, text.slice(7).trim()) : dotGit;
};

const commonDirOf = (gitDir) => {
  const file = join(gitDir, "commondir");
  if (!existsSync(file)) return gitDir;
  return resolve(gitDir, readFileSync(file, "utf8").trim());
};

const headCommit = () => {
  const gitDir = gitDirOf(ROOT);
  const head = readFileSync(join(gitDir, "HEAD"), "utf8").trim();
  if (!head.startsWith("ref:")) return head;
  const ref = head.slice(4).trim();
  const common = commonDirOf(gitDir);
  const loose = join(common, ref);
  if (existsSync(loose)) return readFileSync(loose, "utf8").trim();
  const packed = readFileSync(join(common, "packed-refs"), "utf8");
  const line = packed.split("\n").find((l) => l.endsWith(` ${ref}`));
  return line ? line.split(" ")[0] : "unknown";
};

const fixedEntries = () => C.PATHS.map(([name, program, path]) =>
  ({ name, program, path, history: C.replay(M, program, path) }));

const walkEntries = (random) => C.WALKED.flatMap((program) => {
  const seen = new Set();
  const out = [];
  for (let i = 0; i < C.WALKS; i += 1) {
    const path = C.walkPath(M, program, random);
    const key = JSON.stringify(path);
    if (seen.has(key)) continue;
    seen.add(key);
    out.push({ name: `walk:${program}`, program, path,
      history: C.replay(M, program, path) });
  }
  return out;
});

const mismatchEntry = () => ({ name: C.MISMATCH.name, program: null,
  path: C.MISMATCH.path, forced: true, history: C.replayMismatch(M) });

// ---- fixtures/issue55: the history field, regenerated ----

const ISSUE55 = join(HERE, "..", "fixtures", "issue55");

const replayFixture = (program, path) => {
  let state = M.initial(program, { limits: { readings: [0] } });
  for (const choice of path) state = M.step(state, choice);
  return M.history(state);
};

// The file must be exactly its JSON on one line, so that rewriting the
// history field changes nothing else.
const rewriteFixture = (name) => {
  const file = join(ISSUE55, name);
  const text = readFileSync(file, "utf8");
  const data = JSON.parse(text);
  if (`${JSON.stringify(data)}\n` !== text) {
    console.log(`FAIL ${name} is not one line of JSON; left as it is`);
    process.exit(1);
  }
  data.history = replayFixture(data.program, data.path);
  writeFileSync(file, `${JSON.stringify(data)}\n`);
  console.log(`rewrote the history of fixtures/issue55/${name}`);
};

const regenerate = () => {
  console.log(`${OUT} exists and is kept; regenerating fixtures/issue55`);
  const names = readdirSync(ISSUE55).filter((n) => n.endsWith(".json"));
  for (const name of names.sort()) rewriteFixture(name);
};

const main = () => {
  if (existsSync(OUT)) return regenerate();
  const entries = [...fixedEntries(), ...walkEntries(C.makeRandom(C.SEED)),
    mismatchEntry()];
  const head = { commit: headCommit(), seed: C.SEED, walks: C.WALKS,
    note: "recorded from the model before de-19's change" };
  const lines = entries.map((entry) => JSON.stringify(entry));
  const text = `{"meta":${JSON.stringify(head)},\n"entries":[\n` +
    `${lines.join(",\n")}\n]}\n`;
  writeFileSync(OUT, text);
  console.log(`wrote ${entries.length} entries to ${OUT}`);
};

main();
