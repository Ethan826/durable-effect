// Shows that mismatched() can fire and does not fire falsely. sample-570.txt is
// an excerpt of a real F-1 baseline log (../cancel-before-id/loop): two
// invocations with error 570, one without, and a ".570Z" timestamp.
import { readFileSync } from "node:fs";
import { mismatched } from "./mismatch.mjs";
const here = new URL(".", import.meta.url).pathname;
const want = JSON.parse(readFileSync(`${here}sample-570.json`, "utf8"));
const got = [...mismatched(readFileSync(`${here}sample-570.txt`, "utf8"))].sort();
const ok = want.length === 2 && JSON.stringify(got) === JSON.stringify(want);
console.log(`570 check: ${ok ? "finds exactly the 2 known mismatches" : `WRONG, got ${got}`}`);
process.exit(ok ? 0 : 1);
