// Compares the speed of the bounded checker at two checkouts. Usage:
//   node scripts/perf-compare.ts BASE_DIR HEAD_DIR ROUNDS TIER_ARG...
// Each round runs verification/rev6-check/tier.mjs once in each checkout,
// with the same arguments, alternating which goes first. Before the first
// round each runs once unmeasured. The comparison is of CPU time (user plus
// system), because elapsed time also counts waiting for other processes.
// Prints Markdown on stdout and progress on stderr. A speed difference does
// not fail the run: exit 1 means that a search failed or its time could not
// be read, and 2 that the arguments are bad.
// Blind spot: a hosted runner's speed can still change within a round, so a
// small difference may go unseen.
import { spawnSync } from "node:child_process"
import { existsSync } from "node:fs"
import { join } from "node:path"
import { Array, Option, Result, pipe } from "effect"
import {
  type Comparison,
  type Side,
  type Times,
  compareTimes,
  minRounds,
  nodesIn,
  orderFor,
  parseTimes,
  searchText,
} from "./perf-stats.ts"

type Job = Readonly<{
  dirs: Readonly<Record<Side, string>>
  rounds: number
  tier: ReadonlyArray<string>
}>
type Run = Readonly<{ side: Side; times: Times; report: string }>
type Round = Readonly<Record<Side, Run>>
type Failure = Readonly<{ code: 1 | 2; message: string }>

const maxRounds = 100
const usage =
  "usage: node scripts/perf-compare.ts BASE_DIR HEAD_DIR ROUNDS " +
  `TIER_ARG...\n  ROUNDS is a whole number from ${minRounds} to ${maxRounds}`
const maxOutputBytes = 64 * 1024 * 1024

const refuse = (message: string): Result.Result<never, Failure> =>
  Result.fail({ code: 2, message })
const failRun = (side: Side, message: string): Result.Result<never, Failure> =>
  Result.fail({ code: 1, message: `${side}: ${message}` })

const checkerIn = (dir: string) => join(dir, "verification", "rev6-check")
const lacksChecker = (dir: string) =>
  !existsSync(join(checkerIn(dir), "tier.mjs"))

const isRounds = (text: string) =>
  /^\d{1,3}$/.test(text) &&
  Number(text) >= minRounds &&
  Number(text) <= maxRounds

const parseJob = (
  argv: ReadonlyArray<string>,
): Result.Result<Job, Failure> => {
  const [base = "", head = "", rounds = "", ...tier] = argv
  if (!isRounds(rounds) || tier.length === 0) return refuse(usage)
  const missing = [base, head].filter(lacksChecker)
  return missing.length > 0
    ? refuse(`no checker in ${missing.join(" or ")}`)
    : Result.succeed({ dirs: { base, head }, rounds: Number(rounds), tier })
}

// bash's own `time` counts the CPU time of node and its worker threads, and
// writes it after everything node wrote. LC_ALL fixes the decimal mark. Six
// decimals, because bash 5.3 misprints a time that rounds up to a whole
// second (6.9996 as "6.:00" at its default three), and at six it need not
// round. Older versions print three however many are asked for.
const timed = "TIMEFORMAT='%6U %6S %6R'; time node tier.mjs \"$@\""

// Quoted, so that a stray character shows.
const tailOf = (stderr: string) => JSON.stringify(stderr.slice(-200))

const runOnce = (job: Job) => (side: Side): Result.Result<Run, Failure> => {
  const done = spawnSync("bash", ["-c", timed, "bash", ...job.tier], {
    cwd: checkerIn(job.dirs[side]),
    encoding: "utf8",
    env: { ...process.env, LC_ALL: "C" },
    maxBuffer: maxOutputBytes,
  })
  if (done.status !== 0) {
    process.stderr.write(`${done.stdout}${done.stderr}`)
    return failRun(side, `tier.mjs exited ${done.status ?? done.signal}`)
  }
  return Option.match(parseTimes(done.stderr), {
    onNone: () => failRun(side, `no CPU time in ${tailOf(done.stderr)}`),
    onSome: (times) => Result.succeed({ side, times, report: done.stdout }),
  })
}

const noteRound = (round: number, { base, head }: Round) => {
  const seconds = (run: Run) => `${run.times.cpu.toFixed(2)} s`
  process.stderr.write(
    `round ${round + 1}: base ${seconds(base)}, head ${seconds(head)}\n`,
  )
}

const runRound = (job: Job) => (round: number) =>
  Result.gen(function* () {
    const [first = "base", second = "head"] = orderFor(round)
    const one = yield* runOnce(job)(first)
    const two = yield* runOnce(job)(second)
    const both: Round =
      first === "base" ? { base: one, head: two } : { base: two, head: one }
    noteRound(round, both)
    return both
  })

const runAll = (job: Job): Result.Result<ReadonlyArray<Round>, Failure> =>
  Result.gen(function* () {
    for (const side of orderFor(0)) yield* runOnce(job)(side)
    const found: Round[] = []
    for (const round of Array.range(0, job.rounds - 1))
      found.push(yield* runRound(job)(round))
    return found
  })

const cpuPair = ({ base, head }: Round) =>
  ({ base: base.times.cpu, head: head.times.cpu })
const reportsOf = ({ base, head }: Round) => [base.report, head.report]

const nodeText = (run: Run) =>
  pipe(
    nodesIn(run.report),
    Option.match({
      onNone: () => "unknown nodes",
      onSome: (nodes) => `${nodes} nodes`,
    }),
  )

const searchLine = (rounds: ReadonlyArray<Round>, { base, head }: Round) => {
  const texts = new Set(rounds.flatMap(reportsOf).map(searchText))
  return texts.size === 1
    ? `Search: identical, ${nodeText(base)}.`
    : `Search: different, base ${nodeText(base)}, head ${nodeText(head)}. ` +
        "The times below are not for the same search."
}

const percent = (ratio: number) => {
  const change = (ratio - 1) * 100
  return `${change < 0 ? "" : "+"}${change.toFixed(1)}%`
}

const verdictLine = (found: Comparison) => {
  const range = `${percent(found.low)} to ${percent(found.high)}`
  const change = `median ${percent(found.median)}, rounds ${range}`
  return found.verdict === "no difference shown"
    ? `CPU time: no difference shown (${change}).`
    : `CPU time: head is ${found.verdict} (${change}).`
}

const row = (round: Round, index: number) => {
  const cells = [round.base.times, round.head.times]
    .flatMap((times) => [times.cpu, times.wall])
    .map((seconds) => seconds.toFixed(2))
  return `| ${index + 1} | ${cells.join(" | ")} |`
}

const table = (rounds: ReadonlyArray<Round>) => [
  "| Round | Base CPU s | Base elapsed s | Head CPU s | Head elapsed s |",
  "|---|---|---|---|---|",
  ...rounds.map(row),
]

const reportFor = (rounds: ReadonlyArray<Round>) =>
  pipe(
    Option.all({
      first: Array.head(rounds),
      found: compareTimes(rounds.map(cpuPair)),
    }),
    Option.map(({ first, found }) =>
      [searchLine(rounds, first), "", verdictLine(found), "", ...table(rounds)]
        .join("\n"),
    ),
    Result.fromOption((): Failure => ({ code: 2, message: usage })),
  )

const finish = Result.match({
  onFailure: ({ code, message }: Failure) => {
    process.stderr.write(`${message}\n`)
    process.exitCode = code
  },
  onSuccess: (report: string) => console.log(report),
})

pipe(
  parseJob(process.argv.slice(2)),
  Result.flatMap(runAll),
  Result.flatMap(reportFor),
  finish,
)
