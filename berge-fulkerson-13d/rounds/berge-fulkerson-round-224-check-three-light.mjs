import assert from 'node:assert/strict';

// A strict five-graph satisfying the support tests from Round 206.
// Its heavy support is C7, a three-vertex path, and six doubled pairs
// in Y = x - 1_H. Vertices 20,21 give the two-point even four-cut.
const order = 22;
const edges = [
  ...Array.from({ length: 7 }, (_, i) => [i, (i + 1) % 7, 2]),
  [7, 8, 2], [8, 9, 2], [0, 8, 1],
  [10, 11, 3], [12, 13, 3], [14, 15, 3],
  [16, 17, 3], [18, 19, 3], [20, 21, 3],
  [7, 10, 1], [7, 12, 1], [7, 14, 1],
  [9, 11, 1], [9, 13, 1], [9, 15, 1],
  [2, 20, 1], [5, 21, 1], [1, 16, 1],
  [3, 18, 1], [4, 19, 1], [6, 17, 1],
  [10, 18, 1], [11, 17, 1], [12, 16, 1],
  [13, 21, 1], [14, 19, 1], [15, 20, 1],
];
const perfectMatching = [
  [0, 8], [7, 10], [9, 11],
  [1, 2], [3, 4], [5, 6],
  [12, 13], [14, 15], [16, 17], [18, 19], [20, 21],
];
const allVertices = (1 << order) - 1;
const key = (a, b) => Math.min(a, b) * order + Math.max(a, b);
const matching = new Set(perfectMatching.map(([a, b]) => key(a, b)));
const weights = new Map(edges.map(([a, b, weight]) => [key(a, b), weight]));
const neighbors = Array.from({ length: order }, () => []);
const support = Array(order).fill(0);
for (const [a, b, weight] of edges) {
  neighbors[a].push([b, weight]);
  neighbors[b].push([a, weight]);
  support[a] |= 1 << b;
  support[b] |= 1 << a;
}

assert.equal(weights.size, edges.length);
assert.equal(edges.length - order + 1, 13);
assert.equal(perfectMatching.flat().length, order);
assert.equal(new Set(perfectMatching.flat()).size, order);
assert(perfectMatching.every(([a, b]) => weights.has(key(a, b))));
assert.equal(perfectMatching.filter(([a, b]) => weights.get(key(a, b)) === 1).length, 3);
for (const adjacent of neighbors) {
  assert.equal(adjacent.reduce((sum, [, weight]) => sum + weight, 0), 5);
}
assert.equal(weights.get(key(20, 21)), 3);
const leftPorts = [2, 15];
const rightPorts = [5, 13];
assert.equal(new Set([...leftPorts, ...rightPorts]).size, 4);
for (const a of leftPorts) {
  assert.equal(weights.get(key(a, 20)), 1);
  for (const b of rightPorts) assert(!weights.has(key(a, b)));
}
for (const b of rightPorts) assert.equal(weights.get(key(b, 21)), 1);

function population(mask) {
  let result = 0;
  for (; mask; mask &= mask - 1) result++;
  return result;
}

function componentsAfterRemoving(removed) {
  const sizes = [];
  let remaining = allVertices ^ removed;
  while (remaining) {
    let pending = remaining & -remaining;
    let size = 0;
    while (pending) {
      const bit = pending & -pending;
      const vertex = 31 - Math.clz32(bit);
      pending ^= bit;
      remaining ^= bit;
      pending |= support[vertex] & remaining;
      size++;
    }
    sizes.push(size);
  }
  return sizes;
}

for (let a = 0; a < order; a++) {
  for (let b = 0; b < a; b++) {
    const pair = (1 << a) | (1 << b);
    assert(population((support[a] | support[b]) & ~pair) >= 4);
    assert.equal(componentsAfterRemoving(pair).length, 1);
    for (let c = 0; c < b; c++) {
      const triple = pair | (1 << c);
      const width = [a, b, c].reduce(
        (sum, vertex) => sum + population(support[vertex] & ~triple), 0,
      );
      assert(width >= 5);
      const sizes = componentsAfterRemoving(triple);
      assert(sizes.length === 1 || (sizes.length === 2 && sizes.includes(1)));
    }
  }
}

// Enumerate one representative of every cut by its Gray code.
// Keep both the original weighted width and the residual weighted width.
let original = 0;
let residual = 0;
let types = 0;
let mask = 0;
let size = 0;
for (let step = 1; step < (1 << (order - 1)); step++) {
  const bit = step & -step;
  const vertex = 31 - Math.clz32(bit);
  const sign = (mask & bit) ? -1 : 1;
  let originalInside = 0;
  let residualInside = 0;
  let insideTypes = 0;
  for (const [other, weight] of neighbors[vertex]) {
    if (!((mask >>> other) & 1)) continue;
    originalInside += weight;
    residualInside += weight - Number(matching.has(key(vertex, other)));
    insideTypes++;
  }
  original += sign * (5 - 2 * originalInside);
  residual += sign * (4 - 2 * residualInside);
  types += sign * (neighbors[vertex].length - 2 * insideTypes);
  size += sign;
  mask ^= bit;

  if (size >= 2 && size <= order - 2) assert(types >= 4);
  if (size & 1) {
    if (size >= 3 && size <= order - 3) assert(original >= 7);
    assert(residual >= 4);
  } else if (size >= 4 && size <= order - 4) {
    assert(original >= 6);
  }
}

// Exact independent matching check. Match an unmatched vertex of least
// available simple degree and memoize the optimum over remaining sets.
const cache = new Map([[0, 0]]);
function minimumLight(remaining) {
  if (cache.has(remaining)) return cache.get(remaining);

  let first;
  let minDegree = order;
  for (let pending = remaining; pending; pending &= pending - 1) {
    const vertex = 31 - Math.clz32(pending & -pending);
    const degree = population(support[vertex] & remaining);
    if (!degree) {
      cache.set(remaining, Infinity);
      return Infinity;
    }
    if (degree < minDegree) {
      first = vertex;
      minDegree = degree;
      if (degree === 1) break;
    }
  }
  let optimal = Infinity;
  for (const [other, weight] of neighbors[first]) {
    if (!((remaining >>> other) & 1)) continue;
    const next = remaining ^ (1 << first) ^ (1 << other);
    optimal = Math.min(optimal, Number(weight === 1) + minimumLight(next));
  }
  cache.set(remaining, optimal);
  return optimal;
}

assert.equal(minimumLight(allVertices), 3);
console.log('22 vertices, dimension 13, minimum 3 unit types; displayed matching is safe.');
