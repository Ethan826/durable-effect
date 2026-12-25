// The decisions of the speed comparison (perf-compare.ts), with no process
// or file in them: the order of the runs, the reading of one run's time and
// report, and the verdict.
import { Array, Option, Order, pipe } from "effect"

/** The two commits compared: `head` is judged against `base`. */
export type Side = "base" | "head"

/** One round's CPU seconds, one run of each side. */
export type Pair = Readonly<Record<Side, number>>

/** One run's time in seconds; `cpu` is user plus system time. */
export type Times = Readonly<Record<"cpu" | "wall", number>>

/** What the rounds show about `head`. */
export type Verdict = "slower" | "faster" | "no difference shown"

/** The head/base ratios over the rounds, and the verdict they support. */
export type Comparison = Readonly<
  Record<"median" | "low" | "high", number> & { verdict: Verdict }
>

/**
 * The fewest rounds that give a verdict. The lowest and highest of n
 * independent ratios contain the median ratio with probability at least
 * 1 - 2^(1 - n), the sign test's confidence interval for a median (Conover,
 * Practical Nonparametric Statistics). Six rounds are the first to pass 95%
 * (96.9%).
 */
export const minRounds = 6

/**
 * Which side runs first in a round, counted from 0. The sides alternate, so
 * a runner that slows down or speeds up over the job favours neither.
 */
export const orderFor = (round: number): ReadonlyArray<Side> =>
  round % 2 === 0 ? ["base", "head"] : ["head", "base"]

const timeLine = /(?:^|\n)(\d+\.\d+) (\d+\.\d+) (\d+\.\d+)\n$/

const timesFrom = (match: RegExpExecArray): Times => ({
  cpu: Number(match[1]) + Number(match[2]),
  wall: Number(match[3]),
})

const usedCpu = (times: Times): boolean => times.cpu > 0

/**
 * The times in the last line of a run's stderr, which bash writes as user,
 * system and elapsed seconds. None if the last line is anything else, or if
 * the run used no measurable CPU time, since no ratio can be taken of it.
 */
export const parseTimes = (stderr: string): Option.Option<Times> =>
  pipe(
    Option.fromNullishOr(timeLine.exec(stderr)),
    Option.map(timesFrom),
    Option.filter(usedCpu),
  )

const ratioOf = (pair: Pair): number => pair.head / pair.base

const verdictFor = (low: number, high: number): Verdict => {
  if (low > 1) return "slower"
  return high < 1 ? "faster" : "no difference shown"
}

const compareRatios = (sorted: ReadonlyArray<number>) => {
  const at = (index: number) => Array.get(sorted, index)
  const half = (sorted.length - 1) / 2
  return pipe(
    Option.all({
      low: at(0),
      high: at(sorted.length - 1),
      below: at(Math.floor(half)),
      above: at(Math.ceil(half)),
    }),
    Option.map(({ low, high, below, above }): Comparison => ({
      median: (below + above) / 2,
      low,
      high,
      verdict: verdictFor(low, high),
    })),
  )
}

/**
 * Compares the sides over the rounds. `head` is slower or faster only if it
 * was so in every round; see `minRounds` for how often that misleads. None
 * with fewer rounds than `minRounds`.
 */
export const compareTimes = (
  pairs: ReadonlyArray<Pair>,
): Option.Option<Comparison> =>
  pairs.length < minRounds
    ? Option.none()
    : compareRatios(Array.sort(pairs.map(ratioOf), Order.Number))

/**
 * A tier report without its elapsed time, the one part that may change
 * between two runs of the same search.
 */
export const searchText = (report: string): string =>
  report.replace(/, \d+ s on \d+ workers/, "")

/** The number of nodes a tier report says were searched. */
export const nodesIn = (report: string): Option.Option<number> =>
  pipe(
    Option.fromNullishOr(/ (\d+) nodes,/.exec(report)),
    Option.map((match) => Number(match[1])),
  )
