// Fails unless a sampler output meets review 5's conditions. Usage: node judge.mjs FILE
import { readFileSync } from "node:fs";
const lines = readFileSync(process.argv[2], "utf8").trim().split("\n");
const head = JSON.parse(lines.find((l) => l.startsWith("{")) ?? "null");
const row = (name) => {
  const line = lines.find((l) => l.startsWith(name.padEnd(22)));
  return line && JSON.parse(line.slice(22));
};
const problems = [];
const need = (ok, what) => { if (!ok) problems.push(what); };
need(head && head.distinct > 1000, "fewer than 1000 distinct programs");
need(head?.eachVersusOrphanDiffer === 0, "the two forms of the rule differ");
const names = ["snapshot+exit", "each+exit", "each+exit+inherit",
  "orphan+exit", "orphan+exit+inherit", "MUTANT all"];
for (const n of names) need(row(n)?.unknown === 0, `unknown creators: ${n}`);
need(row("MUTANT all")?.lost > 0, "the mutant was not caught");
const lost = lines.filter((l) => l.startsWith("LOST "));
need(lost.length === row("orphan+exit+inherit")?.lost, "LOST lines missing");
const odd = lost.filter((l) => !/[HV]\(/.test(l.split(" ")[1]));
need(odd.length === 0, `lost with no detached fiber: ${odd.slice(0, 5)}`);
console.log(lines.filter((l) => !l.startsWith("LOST ")).join("\n"));
console.log(problems.length ? `FAIL ${problems.join("; ")}` : "PASS");
process.exit(problems.length ? 1 : 0);
