// The seeded generator the sampling tools share. ../random.test.mjs
// checks that it does not repeat.

/**
 * Tommy Ettinger's mulberry32: 32 bits of state and a period of 2^32.
 * Its products go through Math.imul, because a product in doubles is
 * rounded past 2^53 and the seed then falls into a short cycle.
 */
export const generator = (seed) => () => {
  seed = (seed + 0x6d2b79f5) | 0;
  let t = Math.imul(seed ^ (seed >>> 15), 1 | seed);
  t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t;
  return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
};
