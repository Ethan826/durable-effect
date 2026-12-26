// The small SVG writer the onion drawing uses: numbers, escaping, element
// text, word wrap and the shared style sheet. Adapted from the onion
// drawing in the decision-core-architecture skill (diagram/onion.ts).

/** A number with at most two decimals and no trailing zeros. */
export const num = (n: number): string => n.toFixed(2).replace(/\.?0+$/, "")

/** Text made safe for an XML element or attribute. */
export const escapeXml = (text: string): string => text
  .replaceAll("&", "&amp;").replaceAll("<", "&lt;")
  .replaceAll(">", "&gt;").replaceAll("\"", "&quot;")

/** Words joined into lines of at most `width` characters. */
export const wrap = (text: string, width: number): ReadonlyArray<string> =>
  text.split(/\s+/).filter((word) => word !== "")
    .reduce<ReadonlyArray<string>>((lines, word) => {
      const last = lines.at(-1)
      return last !== undefined && last.length + 1 + word.length <= width
        ? [...lines.slice(0, -1), `${last} ${word}`]
        : [...lines, word]
    }, [])

/** An element's attributes, already formatted as strings. */
export type Attrs = Readonly<Record<string, string>>

const attrText = (attrs: Attrs): string => Object.entries(attrs)
  .map(([key, value]) => ` ${key}="${value}"`).join("")

/** An XML element; with no body it is written self-closing. */
export const tag = (name: string, attrs: Attrs, body?: string): string =>
  body === undefined
    ? `<${name}${attrText(attrs)}/>`
    : `<${name}${attrText(attrs)}>${body}</${name}>`

const STYLE_LIGHT = [
  "text { font-family: -apple-system, BlinkMacSystemFont, \"Segoe UI\",",
  "  Helvetica, Arial, sans-serif; fill: #1f2328; }",
  ".name { font-size: 15px; font-weight: 600; }",
  ".note, .small { font-size: 12px; fill: #59636e; }",
  ".ring { stroke: #59636e; stroke-width: 1.5; }",
  ".planned { stroke-dasharray: 6 5; }",
  ".divider { stroke: #59636e; stroke-width: 1.5; }",
  ".arrow { stroke: #1f2328; stroke-width: 2; fill: none; }",
  ".arrowhead { fill: #1f2328; }",
  ".f0 { fill: #ddf4ff; } .f1 { fill: #dafbe1; } .f2 { fill: #fff8c5; }",
  ".f3 { fill: #ffeff7; } .f4 { fill: #f6f8fa; }",
]

const STYLE_DARK = [
  "@media (prefers-color-scheme: dark) {",
  "  text { fill: #f0f6fc; }",
  "  .note, .small { fill: #9198a1; }",
  "  .ring, .divider { stroke: #9198a1; }",
  "  .arrow { stroke: #f0f6fc; }",
  "  .arrowhead { fill: #f0f6fc; }",
  "  .f0 { fill: #0d2a4a; } .f1 { fill: #12361f; } .f2 { fill: #3a3210; }",
  "  .f3 { fill: #3b1d33; } .f4 { fill: #1e2530; }",
  "}",
]

/**
 * The style sheet: light colors, and dark ones under
 * `prefers-color-scheme`. Plain classes, since rsvg-convert ignores var().
 */
export const STYLE = [...STYLE_LIGHT, ...STYLE_DARK]
  .map((line) => `    ${line}`).join("\n")

/** The arrowhead marker the inward arrow ends with. */
export const ARROWHEAD = tag("marker", {
  id: "head", viewBox: "0 0 10 10", refX: "9", refY: "5",
  markerWidth: "8", markerHeight: "8", orient: "auto",
}, tag("path", { class: "arrowhead", d: "M 0 0 L 10 5 L 0 10 z" }))
