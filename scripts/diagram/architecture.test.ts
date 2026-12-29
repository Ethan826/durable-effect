import { describe, expect, test } from "bun:test"
import { readdirSync, readFileSync } from "node:fs"
import { join } from "node:path"
import { architecture, layerImports } from "./architecture.ts"
import { renderOnion, specProblems } from "./onion.ts"

// The drawing in the README is checked against the code it draws: the
// committed SVG must be what the spec renders, and the spec's layers and
// import lists must match the imports the adapter's modules really make.
// A stale or hand-edited drawing, or a drawing that disagrees with the
// code, fails here.

const root = join(import.meta.dir, "..", "..")
const adapterDir = join(root, "src", "adapter")
const svgPath = join(root, "docs", "architecture.svg")

const builtLayers = architecture.rings.flat().filter((l) => !l.planned)
const readSource = (path: string): string =>
  readFileSync(join(root, path), "utf8")

const adapterModules = (): ReadonlyArray<string> =>
  readdirSync(adapterDir)
    .filter((name) => name.endsWith(".ts"))
    .map((name) => `src/adapter/${name}`)
    .sort()

describe("the architecture diagram", () => {
  test("the spec is well formed", () => {
    expect(specProblems(architecture)).toEqual([])
  })

  test("every adapter module is in exactly one layer", () => {
    const listed = builtLayers.flatMap((l) => l.files).sort()
    expect(listed).toEqual([...adapterModules()])
  })

  test("a planned layer lists no files", () => {
    const planned = architecture.rings.flat().filter((l) => l.planned)
    expect(planned.flatMap((l) => l.files)).toEqual([])
  })

  test("each layer imports exactly the layers it lists", () => {
    const actual = layerImports(architecture, readSource)
    const declared = Object.fromEntries(
      builtLayers.map((l) => [l.name, [...l.imports].sort()]),
    )
    expect(actual).toEqual(declared)
  })

  test("the committed SVG is what the spec renders", () => {
    expect(readFileSync(svgPath, "utf8")).toBe(renderOnion(architecture))
  })
})
