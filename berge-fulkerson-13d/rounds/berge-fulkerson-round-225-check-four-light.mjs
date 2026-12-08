import assert from 'node:assert/strict';

// Two simple four-regular quotients on twelve points. Use --twins for
// the triangle-free quotient with twin unsplit vertices. At each split
// vertex, the pairing is applied to its neighbors in ascending order.
const standard = {
  quotientNeighbors: [
    [4, 5, 10, 11], [2, 5, 6, 7], [1, 5, 8, 9], [4, 8, 10, 11],
    [0, 3, 9, 11], [0, 1, 2, 6], [1, 5, 7, 8], [1, 6, 9, 11],
    [2, 3, 6, 10], [2, 4, 7, 10], [0, 3, 8, 9], [0, 3, 4, 7],
  ],
  split: [0, 1, -1, 0, -1, 1, 1, 1, 1, 0, 1, 0],
  hamilton: [0, 4, 3, 10, 8, 6, 1, 5, 2, 9, 7, 11],
  projectedMatching: [[2, 8], [8, 3], [3, 11], [11, 4]],
  minimum: 4,
};
const twins = {
  quotientNeighbors: [
    [2, 3, 4, 5], [2, 3, 4, 5], [0, 1, 6, 7], [0, 1, 6, 8],
    [0, 1, 9, 10], [0, 1, 9, 11], [2, 3, 10, 11], [2, 9, 10, 11],
    [3, 9, 10, 11], [4, 5, 7, 8], [4, 6, 7, 8], [5, 6, 7, 8],
  ],
  split: [-1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  hamilton: [0, 3, 8, 10, 6, 2, 1, 5, 11, 7, 9, 4],
  projectedMatching: [[0, 2], [2, 7], [7, 10], [10, 4], [4, 1]],
  minimum: 5,
};
const { quotientNeighbors, split, hamilton, projectedMatching, minimum } =
  process.argv.includes('--twins') ? twins : standard;
const pairings = [[0, 1, 2, 3], [0, 2, 1, 3], [0, 3, 1, 2]];
const quotientOrder = quotientNeighbors.length;

assert.equal(new Set(hamilton).size, quotientOrder);
assert(hamilton.every((vertex, i) =>
  quotientNeighbors[vertex].includes(hamilton[(i + 1) % quotientOrder]),
));

const key = (a, b) => Math.min(a, b) * 32 + Math.max(a, b);
const spanningCycle = new Set(hamilton.map((v, i) =>
  key(v, hamilton[(i + 1) % quotientOrder]),
));
assert(projectedMatching.every(([a, b]) => !spanningCycle.has(key(a, b))));

let order = 0;
const copies = split.map(state => state < 0 ? [order++] : [order++, order++]);
function half(vertex, neighbor) {
  if (split[vertex] < 0) return 0;
  const position = quotientNeighbors[vertex].indexOf(neighbor);
  assert(position >= 0);
  return Math.floor(pairings[split[vertex]].indexOf(position) / 2);
}

const edges = [];
for (const [vertex, neighbors] of quotientNeighbors.entries()) {
  assert.equal(neighbors.length, 4);
  for (const neighbor of neighbors) {
    assert(quotientNeighbors[neighbor].includes(vertex));
    if (vertex < neighbor) {
      edges.push([
        copies[vertex][half(vertex, neighbor)],
        copies[neighbor][half(neighbor, vertex)],
        1,
      ]);
    }
  }
  if (split[vertex] >= 0) edges.push([...copies[vertex], 2]);
}
assert.equal(order, 22);
assert.equal(edges.length - order + 1, 13);

const usedAtQuotient = new Set(projectedMatching.flat());
const matching = projectedMatching.map(([a, b]) =>
  [copies[a][half(a, b)], copies[b][half(b, a)]],
);
for (const [vertex, endpoints] of copies.entries()) {
  if (endpoints.length === 2 && !usedAtQuotient.has(vertex)) matching.push(endpoints);
}
assert.equal(matching.flat().length, order);
assert.equal(new Set(matching.flat()).size, order);
const selected = new Set(matching.map(([a, b]) => key(a, b)));
const adjacency = Array.from({ length: order }, () => []);
const support = Array(order).fill(0);
for (const [a, b, weight] of edges) {
  adjacency[a].push([b, weight]);
  adjacency[b].push([a, weight]);
  support[a] |= 1 << b;
  support[b] |= 1 << a;
}
const weights = new Map(edges.map(([a, b, weight]) => [key(a, b), weight]));
assert.equal(weights.size, edges.length);
assert.equal(matching.filter(([a, b]) => weights.get(key(a, b)) === 1).length, minimum);
for (const adjacent of adjacency) {
  assert.equal(adjacent.reduce((sum, [, weight]) => sum + weight, 0), 4);
}
for (const [a, b, weight] of edges) {
  if (weight !== 2) continue;
  const left = adjacency[a].filter(([vertex]) => vertex !== b);
  const right = adjacency[b].filter(([vertex]) => vertex !== a);
  assert.equal(new Set([...left, ...right].map(([vertex]) => vertex)).size, 4);
  assert(!left.some(([u]) => right.some(([v]) => weights.has(key(u, v)))));
}

const full = (1 << order) - 1;
function popcount(mask) {
  let count = 0;
  for (; mask; mask &= mask - 1) count++;
  return count;
}
function components(removed) {
  let remaining = full ^ removed;
  const sizes = [];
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
    assert(popcount((support[a] | support[b]) & ~pair) >= 4);
    assert.equal(components(pair).length, 1);
    for (let c = 0; c < b; c++) {
      const triple = pair | (1 << c);
      assert([a, b, c].reduce((sum, v) => sum + popcount(support[v] & ~triple), 0) >= 5);
      const sizes = components(triple);
      assert(sizes.length === 1 || (sizes.length === 2 && sizes.includes(1)));
    }
  }
}

let mask = 0;
let size = 0;
let capacity = 0;
let residual = 0;
let types = 0;
// Exactly one shore per complementary pair, in Gray-code order.
for (let step = 1; step < (1 << (order - 1)); step++) {
  const bit = step & -step;
  const vertex = 31 - Math.clz32(bit);
  const sign = (mask & bit) ? -1 : 1;
  let inside = 0;
  let residualInside = 0;
  let typesInside = 0;
  for (const [neighbor, weight] of adjacency[vertex]) {
    if (!((mask >>> neighbor) & 1)) continue;
    inside += weight;
    residualInside += weight - Number(selected.has(key(vertex, neighbor)));
    typesInside++;
  }
  capacity += sign * (4 - 2 * inside);
  residual += sign * (3 - 2 * residualInside);
  types += sign * (adjacency[vertex].length - 2 * typesInside);
  size += sign;
  mask ^= bit;

  if (size >= 2 && size <= order - 2) assert(types >= 4);
  if (size & 1) {
    if (size >= 3 && size <= order - 3) assert(capacity >= 6);
    assert(residual >= 3);
  } else if (size >= 4 && size <= order - 4) {
    assert(capacity >= 6);
  }
}

const optimum = new Map([[0, 0]]);
function minimumUnitEdges(remaining) {
  if (optimum.has(remaining)) return optimum.get(remaining);
  const first = 31 - Math.clz32(remaining & -remaining);
  let best = Infinity;
  for (const [neighbor, weight] of adjacency[first]) {
    if (!((remaining >>> neighbor) & 1)) continue;
    const next = remaining ^ (1 << first) ^ (1 << neighbor);
    best = Math.min(best, Number(weight === 1) + minimumUnitEdges(next));
  }
  optimum.set(remaining, best);
  return best;
}
assert.equal(minimumUnitEdges(full), minimum);
console.log(`22 vertices, dimension 13, minimum ${minimum} unit types; Hamilton-complement match is safe.`);
