import { afterAll, expect, test } from "bun:test"
import { mkdirSync, mkdtempSync, rmSync, writeFileSync } from "node:fs"
import { tmpdir } from "node:os"
import { join } from "node:path"

const script = join(import.meta.dir, "perf-compare.ts")
const scratch = mkdtempSync(join(tmpdir(), "perf-compare-"))
afterAll(() => rmSync(scratch, { recursive: true, force: true }))

// A stand-in for tier.mjs: a fixed amount of work, then a report. It does
// not read the clock, so load on the machine does not change its CPU time
// by much.
const fakeTier = (work: number, nodes: number, code: number) => `
let sum = 0
for (let i = 0; i < ${work}; i += 1) sum = (sum + i * i) % 1000003
process.stderr.write("progress " + sum + "\\n")
console.log("== tier main: 1 programs, ${nodes} nodes, 1 leaves, 1 s on " +
  process.argv[5] + " workers")
console.log(${code} === 0 ? "TIER PASSES" : "TIER FAILS")
process.exitCode = ${code}
`

const checkout = (name: string, work: number, nodes = 10, code = 0) => {
  const dir = join(scratch, name)
  const home = join(dir, "verification", "rev6-check")
  mkdirSync(home, { recursive: true })
  writeFileSync(join(home, "tier.mjs"), fakeTier(work, nodes, code))
  return dir
}

const tierArgs = ["1", "1", "1", "1", "100", "main"]
const compare = (args: ReadonlyArray<string>) => {
  const run = Bun.spawnSync(["node", script, ...args])
  return {
    code: run.exitCode,
    out: run.stdout.toString(),
    err: run.stderr.toString(),
  }
}

const light = checkout("light", 0)
const heavy = checkout("heavy", 3e6)

test("reports a head that does far more work as slower", () => {
  const { code, out } = compare([light, heavy, "6", ...tierArgs])
  expect(out).toContain("CPU time: head is slower")
  expect(out).toContain("Search: identical, 10 nodes")
  expect(code).toBe(0)
}, 60_000)

test("swapping the sides reports it as faster", () => {
  const { code, out } = compare([heavy, light, "6", ...tierArgs])
  expect(out).toContain("CPU time: head is faster")
  expect(code).toBe(0)
}, 60_000)

test("says when the two searches differ, with both node counts", () => {
  const other = checkout("other", 0, 11)
  const { code, out } = compare([light, other, "6", ...tierArgs])
  expect(out).toContain("Search: different, base 10 nodes, head 11 nodes")
  expect(code).toBe(0)
}, 60_000)

test("a failing search stops the comparison and names the side", () => {
  const broken = checkout("broken", 0, 10, 1)
  const { code, out, err } = compare([light, broken, "6", ...tierArgs])
  expect(err).toContain("head: tier.mjs exited 1")
  expect(out).not.toContain("CPU time")
  expect(code).toBe(1)
}, 60_000)

for (const rounds of ["5", "0", "-6", "six", "6.5", "101"]) {
  test(`refuses ${rounds} rounds`, () => {
    const { code, err } = compare([light, light, rounds, ...tierArgs])
    expect(err).toContain("usage:")
    expect(code).toBe(2)
  })
}

test("refuses a missing checker", () => {
  const missing = join(scratch, "nowhere")
  const { code, err } = compare([light, missing, "6", ...tierArgs])
  expect(err).toContain("no checker")
  expect(code).toBe(2)
})
