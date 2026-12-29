// random.test.mjs: self-check of the generators behind sampled counts.
// 1. tools/random.mjs does not repeat within 100,000 draws.
// 2. No .mjs file here multiplies by a large literal with `*`. A product
//    past 2^53 is rounded, and a seed updated that way soon cycles. The
//    scan reads the syntax tree and resolves a `const` number in the same
//    file. It does not see an imported or computed multiplier.
// Prints "all passed", or FAIL lines and exits 1.
import { readdirSync, readFileSync } from "node:fs";
import ts from "typescript-ast";
import { generator } from "./tools/random.mjs";

let failures = 0;
const checkEqual = (got, want, what) => {
  if (JSON.stringify(got) === JSON.stringify(want)) return;
  console.log(`FAIL ${what}: expected ${JSON.stringify(want)}, `
    + `got ${JSON.stringify(got)}`);
  failures += 1;
};

// Among 100,000 draws from 2^32 values, about one pair should collide.
const draws = 100_000;
const collisionsAllowed = 20;
const repeats = (seed) => {
  const random = generator(seed);
  const seen = new Set(Array.from({ length: draws }, random));
  return draws - seen.size;
};
for (const seed of [7, 48]) {
  const count = repeats(seed);
  if (count > collisionsAllowed) {
    console.log(`FAIL seed ${seed}: ${count} of ${draws} draws repeat`);
    failures += 1;
  }
}

// A 32-bit seed times a literal up to 2^21 stays exact in a double.
const exactLimit = 2 ** 21;
const nodesOf = (node) => {
  const children = [];
  ts.forEachChild(node, (child) => { children.push(child); });
  return [node, ...children.flatMap(nodesOf)];
};
const isConstNumber = (node) => ts.isVariableDeclaration(node)
  && (node.parent.flags & ts.NodeFlags.Const) !== 0
  && node.initializer !== undefined
  && ts.isNumericLiteral(node.initializer);
const products = [
  ts.SyntaxKind.AsteriskToken, ts.SyntaxKind.AsteriskEqualsToken,
];
const isProduct = (node) => ts.isBinaryExpression(node)
  && products.includes(node.operatorToken.kind);

// The line of every product with a large number, or a refusal to judge.
const largeProducts = (name, text) => {
  const file = ts.createSourceFile(
    name, text, ts.ScriptTarget.Latest, true, ts.ScriptKind.JS);
  if (file.parseDiagnostics.length > 0) return ["does not parse"];
  const nodes = nodesOf(file);
  const numbers = new Map(nodes.filter(isConstNumber)
    .map((node) => [node.name.text, Number(node.initializer.text)]));
  const valueOf = (node) => {
    if (ts.isParenthesizedExpression(node)) return valueOf(node.expression);
    if (ts.isNumericLiteral(node)) return Number(node.text);
    return ts.isIdentifier(node) ? numbers.get(node.text) ?? 0 : 0;
  };
  const isLarge = (node) =>
    Math.max(valueOf(node.left), valueOf(node.right)) > exactLimit;
  return nodes.filter(isProduct).filter(isLarge).map((node) =>
    file.getLineAndCharacterOfPosition(node.getStart(file)).line + 1);
};

const fixtures = [
  ["the old tools' form", "s = (s * 1103515245 + 1) & 0x7fffffff;", [1]],
  ["literal first", "\ns = (1103515245 * s + 1) % 2 ** 31;", [2]],
  ["assignment", "s *= 0x41c64e6d;", [1]],
  ["named", "const a = 1103515245;\ns = s * (a) + 1;", [2]],
  ["Math.imul", "s = (Math.imul(s, 1103515245) + 1) >>> 0;", []],
  ["at the limit", "s = s * 2097152;", []],
  ["string and comment", "x = 's * 1103515245'; // s * 1103515245", []],
  ["broken file", "s = (s * ;", ["does not parse"]],
];
for (const [what, text, want] of fixtures) {
  checkEqual(largeProducts("fixture.mjs", text), want, what);
}

// Every module in this directory tree, with a floor and a named member.
const here = new URL("./", import.meta.url);
const files = readdirSync(here, { recursive: true })
  .filter((name) => name.endsWith(".mjs"));
const fewestFiles = 60;
checkEqual(files.length >= fewestFiles, true, `${files.length} files found`);
checkEqual(files.includes("tools/estimate-tier.mjs"), true, "tools scanned");
for (const name of files) {
  const text = readFileSync(new URL(name, here), "utf8");
  checkEqual(largeProducts(name, text), [], `${name}, lines with a product`);
}

if (failures > 0) process.exit(1);
console.log(`all passed (${files.length} files scanned)`);
