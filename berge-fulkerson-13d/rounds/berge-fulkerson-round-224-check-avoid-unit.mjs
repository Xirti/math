import assert from 'node:assert/strict';

// Check strict four-graphs with twelve vertices and exactly two vertices
// of simple degree four. Each of the other ten vertices has one doubled
// incident type, so those ten vertices form five fixed heavy pairs.
const order = 12;
const vertexMask = (1 << order) - 1;
const heavyPairs = Array.from({ length: 5 }, (_, i) => [2 * i, 2 * i + 1, 2]);

function* combinations(size, range, start = 0, prefix = []) {
  if (size === 0) {
    yield prefix;
    return;
  }
  for (let item = start; item <= range - size; item++) {
    yield* combinations(size - 1, range, item + 1, [...prefix, item]);
  }
}

const oddShores = (size) => [...combinations(size, order)]
  .map((shore) => shore.reduce((mask, vertex) => mask | (1 << vertex), 0));
const triples = oddShores(3);
const quintuples = oddShores(5);

function* completeLightSupport(remaining, edges = []) {
  const first = remaining.findIndex((degree) => degree > 0);
  if (first < 0) {
    yield edges;
    return;
  }
  const needed = remaining[first];
  const neighbors = [];
  for (let next = first + 1; next < remaining.length; next++) {
    if (remaining[next] > 0 && next !== (first ^ 1)) neighbors.push(next);
  }
  remaining[first] = 0;
  for (const choices of combinations(needed, neighbors.length)) {
    const taken = choices.map((index) => neighbors[index]);
    for (const next of taken) remaining[next]--;
    const extra = taken.map((next) => [first, next, 1]);
    yield* completeLightSupport(remaining, [...edges, ...extra]);
    for (const next of taken) remaining[next]++;
  }
  remaining[first] = needed;
}

function* layouts(joined) {
  const fanSize = joined ? 3 : 4;
  // One high vertex cannot meet two ends of a heavy pair, because the
  // resulting three-point shore has cut weight at most four. Relabeling
  // the pairs and their ends therefore fixes the first high vertex's fan.
  const firstFan = Array.from({ length: fanSize }, (_, pair) => [2 * pair, 10, 1]);
  for (const pairChoices of combinations(fanSize, heavyPairs.length)) {
    for (let phase = 0; phase < (1 << fanSize); phase++) {
      const secondFan = pairChoices.map((pair, index) => [2 * pair + ((phase >> index) & 1), 11, 1]);
      const fixed = [...firstFan, ...secondFan];
      if (joined) fixed.push([10, 11, 1]);
      const remaining = Array(10).fill(2);
      for (const [vertex] of fixed) {
        if (vertex < remaining.length) remaining[vertex]--;
      }
      for (const lightEdges of completeLightSupport(remaining)) {
        yield [...heavyPairs, ...fixed, ...lightEdges];
      }
    }
  }
}

function matchings(edges) {
  const adjacent = Array.from({ length: order }, () => []);
  for (const [index, [u, v]] of edges.entries()) {
    adjacent[u].push([v, index]);
    adjacent[v].push([u, index]);
  }
  const result = [];
  function search(available, chosen) {
    if (available === 0) {
      result.push(chosen);
      return;
    }
    const firstBit = available & -available;
    const first = 31 - Math.clz32(firstBit);
    for (const [next, edge] of adjacent[first]) {
      const bit = 1 << next;
      if (available & bit) search(available ^ firstBit ^ bit, chosen | (1 << edge));
    }
  }
  search(vertexMask, 0);
  return result;
}

function bitCount(mask) {
  let count = 0;
  while (mask !== 0) {
    mask &= mask - 1;
    count++;
  }
  return count;
}

function cut(edges, shore) {
  let weight = 0;
  let types = 0;
  for (const [index, [u, v, multiplicity]] of edges.entries()) {
    if (!(((shore >> u) ^ (shore >> v)) & 1)) continue;
    weight += multiplicity;
    types |= 1 << index;
  }
  return { weight, types };
}

function verify(joined) {
  const counts = { generated: 0, strict: 0 };
  for (const edges of layouts(joined)) {
    counts.generated++;
    // Every nontrivial odd shore has a three- or five-point orientation.
    // This tests all such shores, including triangles of unit types.
    if (triples.some((shore) => cut(edges, shore).weight < 6)) continue;
    const fiveCuts = quintuples.map((shore) => cut(edges, shore));
    if (fiveCuts.some(({ weight }) => weight < 6)) continue;
    counts.strict++;
    // Only a five-crossing matching at a cut of weight six can fail.
    const dangerous = fiveCuts.filter(({ weight }) => weight === 6);
    const safe = matchings(edges).filter((row) => dangerous.every(({ types }) => bitCount(types & row) !== 5));
    assert.ok(safe.length > 0);
    for (const [index, [,, weight]] of edges.entries()) {
      if (weight === 1) assert.ok(safe.some((row) => !(row & (1 << index))));
    }
  }
  return counts;
}

const counts = { adjacent: verify(true), nonadjacent: verify(false) };
assert.deepEqual(counts, {
  adjacent: { generated: 116631, strict: 54756 },
  nonadjacent: { generated: 31962, strict: 18954 },
});
console.table(counts);
