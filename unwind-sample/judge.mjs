// Fails unless the Supervisor method equals the reference. node judge.mjs FILE
import { readFileSync } from "node:fs";
const text = readFileSync(process.argv[2], "utf8");
const lines = text.slice(0, text.indexOf("\nshortest")).trim().split("\n");
const head = JSON.parse(lines[0]);
const row = (name) => {
  const line = lines.find((l) => l.startsWith(name + " {"));
  return line ? JSON.parse(line.slice(name.length + 1)) : undefined;
};
const problems = [];
const need = (ok, what) => { if (!ok) problems.push(what); };
need(text.includes("\nshortest"), "the output is cut short");
need(head.distinct > 1000, "fewer than 1000 distinct programs");
need(row("sup") === undefined, "the Supervisor method differs");
need(row("wrap") && !row("wrap").unknown, "unknown creator in the reference");
for (const m of ["MUTANT parent", "MUTANT running", "MUTANT all"]) {
  need(row(m)?.["mark lost"] > 0, `${m} was not caught`);
}
console.log(lines.join("\n"));
console.log(problems.length ? `FAIL ${problems.join("; ")}` : "PASS");
process.exit(problems.length ? 1 : 0);
