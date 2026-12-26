// Draws layers of modules as concentric rings, the innermost at the center,
// with each layer's import list beside the rings, as an SVG. The output is
// a pure function of the spec, so a test can require the committed SVG to
// equal renderOnion(spec) byte for byte. Adapted from the onion drawing in
// the decision-core-architecture skill (diagram/onion.ts): the same
// geometry and colors, rewritten to this repository's house style.

import { ARROWHEAD, escapeXml, num, STYLE, tag, wrap } from "./svg.ts"

/** One layer: a group of source files drawn as a ring or half a ring. */
export interface OnionLayer {
  /** Name drawn in the ring and the legend. */
  readonly name: string
  /** Short subtitle under the name. */
  readonly note: string
  /** A planned layer holds no code yet; its ring is drawn dashed. */
  readonly planned: boolean
  /** The layer's files, relative to the repository root. */
  readonly files: ReadonlyArray<string>
  /** Names of the layers this one imports. */
  readonly imports: ReadonlyArray<string>
}

/** The rings from the center outward, with a caption and a title. */
export interface OnionSpec {
  /** Rings from the center out; a ring of two layers is split in half. */
  readonly rings: ReadonlyArray<ReadonlyArray<OnionLayer>>
  /** Caption under the legend, wrapped to fit. */
  readonly caption: string
  /** Accessible title of the SVG. */
  readonly title: string
}

/**
 * What is wrong with a spec, if anything: no rings, a ring that does not
 * hold one or two layers, or an import that names no layer. The renderer
 * draws only a spec with no problems correctly.
 */
export const specProblems = (spec: OnionSpec): ReadonlyArray<string> => {
  const names = new Set(spec.rings.flat().map((l) => l.name))
  const badRing = (ring: ReadonlyArray<OnionLayer>, i: number) =>
    ring.length === 1 || ring.length === 2 ? [] : [`ring ${i} size`]
  const badImports = (l: OnionLayer) => l.imports
    .filter((name) => !names.has(name))
    .map((name) => `${l.name} imports unknown ${name}`)
  return [
    ...(spec.rings.length === 0 ? ["no rings"] : []),
    ...spec.rings.flatMap(badRing),
    ...spec.rings.flat().flatMap(badImports),
  ]
}

// Sizes in SVG units: the center disc, a split ring, a plain ring, the
// margin, the gap before the legend and its width, a legend entry, a text
// line, and the caption's width in characters.
const CENTER = 70
const SPLIT = 96
const RING = 50
const MARGIN = 20
const LEGEND_GAP = 60
const LEGEND_WIDTH = 300
const ENTRY = 52
const LINE = 17
const CAPTION_CHARS = 44
const LEGEND_TOP = 40

// A split ring is wider so its two half labels fit side by side.
const ringWidth = (ring: ReadonlyArray<OnionLayer>, i: number): number =>
  i === 0 ? CENTER : ring.length === 2 ? SPLIT : RING

const outerRadii = (spec: OnionSpec): ReadonlyArray<number> => spec.rings
  .reduce<ReadonlyArray<number>>(
    (acc, ring, i) => [...acc, (acc.at(-1) ?? 0) + ringWidth(ring, i)], [])

// A legend entry: the layer, its wrapped import lines and the y of its
// name. Each entry is as tall as its lines need.
interface Entry {
  readonly layer: OnionLayer
  readonly lines: ReadonlyArray<string>
  readonly y: number
}

const importLines = (layer: OnionLayer): ReadonlyArray<string> => wrap(
  `imports ${layer.imports.length === 0 ? "nothing" : layer.imports
    .join(", ")}`, CAPTION_CHARS)

// The entries, outermost layer first, each placed below the last.
const entriesOf = (spec: OnionSpec): ReadonlyArray<Entry> =>
  [...spec.rings].reverse().flat().reduce<ReadonlyArray<Entry>>(
    (acc, layer) => {
      const last = acc.at(-1)
      const y = last === undefined ? LEGEND_TOP
        : last.y + ENTRY + (last.lines.length - 1) * LINE
      return [...acc, { layer, lines: importLines(layer), y }]
    }, [])

interface Layout {
  readonly entries: ReadonlyArray<Entry>
  readonly centre: number
  readonly radii: ReadonlyArray<number>
  readonly legendX: number
  readonly width: number
  readonly height: number
  readonly caption: ReadonlyArray<string>
  readonly captionY: number
}

// Where the caption starts: a gap below the legend's last line.
const captionTop = (entries: ReadonlyArray<Entry>): number => {
  const last = entries.at(-1)
  const legendEnd = last === undefined ? LEGEND_TOP
    : last.y + last.lines.length * LINE
  return legendEnd + ENTRY - LINE + 24
}

const layoutOf = (spec: OnionSpec): Layout => {
  const radii = outerRadii(spec)
  const outer = radii.at(-1) ?? 0
  const legendX = MARGIN + 2 * outer + LEGEND_GAP
  const entries = entriesOf(spec)
  const caption = wrap(spec.caption, CAPTION_CHARS)
  const captionY = captionTop(entries)
  const captionEnd = captionY + caption.length * LINE + MARGIN
  return { entries, centre: MARGIN + outer, radii, legendX, caption,
    captionY, width: legendX + LEGEND_WIDTH,
    height: Math.max(2 * (outer + MARGIN), captionEnd) }
}

const outerOf = (l: Layout, i: number): number => l.radii[i] ?? 0
const innerOf = (l: Layout, i: number): number =>
  i === 0 ? 0 : outerOf(l, i - 1)

const circle = (spec: OnionSpec, l: Layout) => (i: number): string => {
  const planned = (spec.rings[i] ?? []).some((layer) => layer.planned)
  const at = num(l.centre)
  return tag("circle", { class: `ring f${i % 5}${planned ? " planned" : ""}`,
    cx: at, cy: at, r: num(outerOf(l, i)) })
}

const label = (x: number, y: number, layer: OnionLayer): string => {
  const at = num(x)
  const note = escapeXml(layer.note) + (layer.planned ? " (planned)" : "")
  const name = tag("tspan", { class: "name", x: at }, escapeXml(layer.name))
  const sub = tag("tspan", { class: "note", x: at, dy: "16" }, note)
  return tag("text", { x: at, y: num(y), "text-anchor": "middle" },
    name + sub)
}

// A one-layer ring's label sits above the center; a split ring's two
// labels sit left and right of it.
const ringLabels = (spec: OnionSpec, l: Layout) =>
  (ring: ReadonlyArray<OnionLayer>, i: number): ReadonlyArray<string> => {
    const mid = (outerOf(l, i) + innerOf(l, i)) / 2
    const top = i === 0 ? l.centre - 8 : l.centre - mid - 6
    const half = (layer: OnionLayer, k: number) =>
      label(l.centre + (k === 0 ? -mid : mid), l.centre - 8, layer)
    return ring.length === 1
      ? ring.map((layer) => label(l.centre, top, layer))
      : ring.map(half)
  }

const divider = (l: Layout) => (i: number): string => {
  const at = num(l.centre)
  const line = (y1: number, y2: number) => tag("line",
    { class: "divider", x1: at, y1: num(y1), x2: at, y2: num(y2) })
  return line(l.centre - outerOf(l, i), l.centre - innerOf(l, i))
    + line(l.centre + innerOf(l, i), l.centre + outerOf(l, i))
}

const arrow = (spec: OnionSpec, l: Layout): string => {
  const from = (l.radii.at(-1) ?? 0) - 8
  const to = innerOf(l, Math.min(1, spec.rings.length - 1)) + 6
  const at = (r: number) => num(l.centre + r * Math.SQRT1_2)
  return tag("line", { class: "arrow", x1: at(from), y1: at(from),
    x2: at(to), y2: at(to), "marker-end": "url(#head)" })
}

const legendEntry = (l: Layout) => (entry: Entry): ReadonlyArray<string> => {
  const x = num(l.legendX)
  const line = (text: string, k: number) => tag("text",
    { class: "small", x, y: num(entry.y + (k + 1) * LINE) }, escapeXml(text))
  return [
    tag("text", { class: "name", x, y: num(entry.y) },
      escapeXml(entry.layer.name)),
    ...entry.lines.map(line),
  ]
}

const captionLine = (l: Layout) => (line: string, i: number): string =>
  tag("text", { class: "small", x: num(l.legendX),
    y: num(l.captionY + i * LINE) }, escapeXml(line))

const opening = (spec: OnionSpec, l: Layout): ReadonlyArray<string> => {
  const [w, h] = [num(l.width), num(l.height)]
  return [
    `<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 ${w} ${h}"`
      + ` width="${w}" height="${h}" role="img" aria-labelledby="t">`,
    `<title id="t">${escapeXml(spec.title)}</title>`,
    `<style>\n${STYLE}\n  </style>`,
    `<defs>${ARROWHEAD}</defs>`,
  ]
}

/**
 * The SVG of a spec: the rings drawn from the outside in so inner rings
 * sit on top, dividers in split rings, the labels, one arrow pointing
 * inward, and the legend with each layer's imports, outermost first.
 */
export const renderOnion = (spec: OnionSpec): string => {
  const l = layoutOf(spec)
  const outsideIn = spec.rings.map((_, i) => spec.rings.length - 1 - i)
  const split = spec.rings
    .flatMap((ring, i) => (ring.length === 2 && i > 0 ? [i] : []))
  return [
    ...opening(spec, l),
    ...outsideIn.map(circle(spec, l)),
    ...split.map(divider(l)),
    ...spec.rings.flatMap(ringLabels(spec, l)),
    ...(spec.rings.length > 1 ? [arrow(spec, l)] : []),
    ...l.entries.flatMap(legendEntry(l)),
    ...l.caption.map(captionLine(l)),
    "</svg>",
    "",
  ].join("\n")
}
