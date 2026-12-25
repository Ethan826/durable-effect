import { describe, expect, test } from "bun:test"
import { Option } from "effect"
import {
  compareTimes,
  minRounds,
  nodesIn,
  orderFor,
  parseTimes,
  searchText,
} from "./perf-stats.ts"

const pair = (base: number, head: number) => ({ base, head })
const repeat = (base: number, head: number) =>
  Array.from({ length: minRounds }, () => pair(base, head))

describe("orderFor alternates which side runs first", () => {
  test("rounds 0 to 3", () => {
    expect([0, 1, 2, 3].map(orderFor)).toEqual([
      ["base", "head"],
      ["head", "base"],
      ["base", "head"],
      ["head", "base"],
    ])
  })
})

describe("parseTimes reads the last line bash wrote", () => {
  test("adds user and system time", () => {
    expect(parseTimes("progress\n1.250 0.250 0.900\n")).toEqual(
      Option.some({ cpu: 1.5, wall: 0.9 }),
    )
  })
  for (const text of ["", "1.0 2.0", "1.0 x 2.0\n", "1.0 2.0 3.0\nlate\n"]) {
    test(`refuses ${JSON.stringify(text)}`, () => {
      expect(parseTimes(text)).toEqual(Option.none())
    })
  }
  test("refuses a comma as the decimal mark", () => {
    expect(parseTimes("1,250 0,250 0,900\n")).toEqual(Option.none())
  })
  test("reads six decimals", () => {
    expect(parseTimes("6.999600 0.372000 3.309125\n")).toEqual(
      Option.some({ cpu: 6.9996 + 0.372, wall: 3.309125 }),
    )
  })
  test("refuses bash 5.3's misprint of 7.000", () => {
    expect(parseTimes("6.:00 0.372 3.309\n")).toEqual(Option.none())
  })
  test("refuses a run that used no CPU", () => {
    expect(parseTimes("0.000 0.000 0.010\n")).toEqual(Option.none())
  })
})

const verdictOf = (pairs: Parameters<typeof compareTimes>[0]) =>
  Option.map(compareTimes(pairs), (found) => found.verdict)

describe("compareTimes gives the verdict", () => {
  test("head above base in every round is slower", () => {
    expect(verdictOf(repeat(2, 3))).toEqual(Option.some("slower"))
  })
  test("head below base in every round is faster", () => {
    expect(verdictOf(repeat(3, 2))).toEqual(Option.some("faster"))
  })
  test("one round the other way shows no difference", () => {
    const mixed = [...repeat(2, 3).slice(1), pair(3, 2)]
    expect(verdictOf(mixed)).toEqual(Option.some("no difference shown"))
  })
  test("equal times show no difference", () => {
    expect(verdictOf(repeat(2, 2))).toEqual(
      Option.some("no difference shown"),
    )
  })
})

describe("compareTimes gives the figures", () => {
  test("gives the median, lowest and highest ratio", () => {
    const heads = [10, 1, 4, 2, 6, 3]
    const found = compareTimes(heads.map((head) => pair(1, head)))
    expect(found).toEqual(
      Option.some({ median: 3.5, low: 1, high: 10,
        verdict: "no difference shown" }),
    )
  })
  test("too few rounds give no verdict", () => {
    expect(compareTimes(repeat(2, 3).slice(1))).toEqual(Option.none())
  })
})

// With no true difference, each round is equally likely to fall on either
// side of 1. Every pattern of sides is tried and the wrong verdicts counted.
test("a false verdict has a chance below 5% at the fewest rounds", () => {
  const patterns = Array.from({ length: 2 ** minRounds }, (_, bits) =>
    Array.from({ length: minRounds }, (_, round) =>
      Math.floor(bits / 2 ** round) % 2 === 0 ? pair(1, 2) : pair(2, 1),
    ),
  )
  const wrong = patterns.filter((pairs) =>
    Option.exists(
      compareTimes(pairs),
      (found) => found.verdict !== "no difference shown",
    ),
  )
  expect(wrong.length).toBe(2)
  expect(wrong.length / patterns.length).toBeLessThan(0.05)
})

describe("the searches' reports", () => {
  const report = (secs: number, nodes: number) =>
    `== tier main: 3 programs, ${nodes} nodes, 9 leaves, ${secs} s on 4 ` +
    "workers\nTIER PASSES\n"

  test("differ in nothing but time: same text", () => {
    expect(searchText(report(3, 50))).toBe(searchText(report(12, 50)))
  })
  test("differ in nodes: different text", () => {
    expect(searchText(report(3, 50))).not.toBe(searchText(report(3, 51)))
  })
  test("nodesIn reads the count", () => {
    expect(nodesIn(report(3, 1234))).toEqual(Option.some(1234))
    expect(nodesIn("TIER PASSES\n")).toEqual(Option.none())
  })
})
