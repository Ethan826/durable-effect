// The adapter's layers, drawn in the README as docs/architecture.svg.
// Regenerate the drawing after changing the spec:
//
//   bun scripts/diagram/architecture.ts > docs/architecture.svg
//
// architecture.test.ts checks the spec against the imports the adapter's
// modules really make, and the committed SVG against the spec.

import { dirname, join } from "node:path"
import ts from "typescript-ast"
import { renderOnion } from "./onion.ts"
import type { OnionLayer, OnionSpec } from "./onion.ts"

const layer = (
  name: string, note: string, files: ReadonlyArray<string>,
  imports: ReadonlyArray<string>,
): OnionLayer => ({
  name, note, planned: false, imports,
  files: files.map((file) => `src/adapter/${file}.ts`),
})

const CAPTION = "Every import points inward, and every module also imports"
  + " effect. The host is whatever implements Interface's Host: today the"
  + " conformance suite's scripted host (conformance/host.ts), and later an"
  + " executor on @restatedev/restate-sdk that runs the adapter inside a"
  + " Restate handler."

/** The adapter's modules as layers, from the host interface outward. */
export const architecture: OnionSpec = {
  rings: [
    [layer("Interface", "host interface", ["Interface"], [])],
    [layer("State", "fibers, tokens", ["State"], ["Interface"])],
    [
      layer("Hooks", "scheduler, guard", ["Guard", "Scheduler"],
        ["Interface", "State"]),
      layer("Durable", "durable ops", ["Durable"], ["Interface", "State"]),
    ],
    [
      layer("Fibers", "registration", ["Fibers"],
        ["Hooks", "Interface", "State"]),
      layer("Services", "Clock, Random", ["Services"],
        ["Durable", "Interface", "State"]),
    ],
    [layer("Runtime", "makeAdapter", ["Runtime"], ["Durable", "Fibers",
      "Hooks", "Interface", "Services", "State"])],
    [{ name: "Executor", note: "on Restate", planned: true, files: [],
      imports: ["Interface", "Runtime"] }],
  ],
  caption: CAPTION,
  title: "The adapter's layers: Interface at the center, then State,"
    + " Hooks and Durable, Fibers and Services, Runtime, and the planned"
    + " Restate executor outside; imports point inward",
}

// The relative modules a file imports, as paths from the repository root.
const relativeImports = (path: string, source: string) => ts
  .createSourceFile(path, source, ts.ScriptTarget.Latest)
  .statements.flatMap((s) =>
    (ts.isImportDeclaration(s) || ts.isExportDeclaration(s))
      && s.moduleSpecifier !== undefined
      && ts.isStringLiteral(s.moduleSpecifier) ? [s.moduleSpecifier.text] : [])
  .filter((specifier) => specifier.startsWith("."))
  .map((specifier) => join(dirname(path), specifier))

/**
 * Each built layer's name, mapped to the sorted names of the other layers
 * its files import. An import of a file that is in no layer appears as
 * that file's path, so a test comparing this with the spec fails on it.
 */
export const layerImports = (
  spec: OnionSpec, read: (path: string) => string,
): Readonly<Record<string, ReadonlyArray<string>>> => {
  const built = spec.rings.flat().filter((l) => !l.planned)
  const owner = new Map(built.flatMap((l) => l.files.map((f) => [f, l.name])))
  const importsOf = (l: OnionLayer) => [...new Set(l.files
    .flatMap((file) => relativeImports(file, read(file)))
    .map((file) => owner.get(file) ?? file)
    .filter((name) => name !== l.name))].sort()
  return Object.fromEntries(built.map((l) => [l.name, importsOf(l)]))
}

if (import.meta.main) {
  process.stdout.write(renderOnion(architecture))
}
