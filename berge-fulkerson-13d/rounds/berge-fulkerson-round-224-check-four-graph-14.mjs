import assert from 'node:assert/strict';

// Strict 14-vertex four-graphs with four vertices of simple degree four.
// A doubled type on a four-cycle is handled by the safe lift in the text.
// The ordinary vertices 0..9 have five fixed doubled pairs.
const order = 14;
const allVertices = (1 << order) - 1;
const ordinary = [...Array(10).keys()];
const high = [0, 1, 2, 3];
const pairs = [0, 1, 2, 3, 4];
const heavyEdges = pairs.map((pair) => [2 * pair, 2 * pair + 1]);

function* combinations(range, size, start = 0, chosen = []) {
  if (size === 0) {
    yield chosen;
    return;
  }
  for (let vertex = start; vertex <= range - size; vertex++) {
    yield* combinations(range, size - 1, vertex + 1, [...chosen, vertex]);
  }
}

function* permutations(values) {
  if (values.length === 0) {
    yield [];
    return;
  }
  for (const [index, value] of values.entries()) {
    for (const tail of permutations(values.filter((_, i) => i !== index))) yield [value, ...tail];
  }
}

const ordinaryTypes = [...combinations(10, 2)].filter(([a, b]) => (a ^ 1) !== b);
const typeIndex = Array.from({ length: 10 }, () => Array(10));
for (const [index, [a, b]] of ordinaryTypes.entries()) typeIndex[a][b] = typeIndex[b][a] = index;
const pairRelabelings = [...permutations(pairs)].flatMap((labels) => {
  return Array.from({ length: 32 }, (_, flips) => {
    const vertex = (v) => 2 * labels[v >> 1] + ((v & 1) ^ ((flips >> (v >> 1)) & 1));
    return ordinaryTypes.map(([a, b]) => typeIndex[vertex(a)][vertex(b)]);
  });
});

function codeOf(types) {
  return types.reduce((code, type) => 64 * code + type, 0);
}

function canonical(types) {
  let bestCode = Infinity;
  let best;
  for (const mapping of pairRelabelings) {
    const image = types.map((index) => mapping[index]).sort((a, b) => a - b);
    const code = codeOf(image);
    if (code < bestCode) {
      bestCode = code;
      best = image;
    }
  }
  return [bestCode, best];
}

function neighborMasks(edges, size) {
  const neighbors = Array(size).fill(0);
  for (const [a, b] of edges) {
    neighbors[a] |= 1 << b;
    neighbors[b] |= 1 << a;
  }
  return neighbors;
}

function admissibleOrdinary(edges) {
  const neighbors = neighborMasks(edges, 10);
  for (const vertex of ordinary) {
    let degree = 0;
    for (let bits = neighbors[vertex]; bits !== 0; bits &= bits - 1) {
      const other = 31 - Math.clz32(bits & -bits);
      degree++;
      if (degree > 2 || (neighbors[vertex] & (1 << (other ^ 1)))) return false;
    }
  }
  for (const [a, b] of heavyEdges) {
    for (let bits = neighbors[a]; bits !== 0; bits &= bits - 1) {
      const other = 31 - Math.clz32(bits & -bits);
      if (neighbors[other] & neighbors[b]) return false;
    }
  }
  return true;
}

// All exclusions above are hereditary. Adding every missing edge to the
// canonical parent of an admissible graph reaches an image of that child.
const ordinaryGraphs = [[[]]];
for (let count = 1; count <= 5; count++) {
  const found = new Map();
  const tested = new Set();
  for (const parent of ordinaryGraphs[count - 1]) {
    for (let edge = 0; edge < ordinaryTypes.length; edge++) {
      if (parent.includes(edge)) continue;
      const child = [...parent, edge].sort((a, b) => a - b);
      const key = codeOf(child);
      if (tested.has(key)) continue;
      tested.add(key);
      if (!admissibleOrdinary(child.map((type) => ordinaryTypes[type]))) continue;
      const [code, representative] = canonical(child);
      found.set(code, representative);
    }
  }
  ordinaryGraphs.push([...found.values()]);
}

// Two disjoint high-side edges, together with the five doubled pairs,
// already give a safe PM. Otherwise the high edges form a star or triangle.
const highGraphs = [
  { shape: 'empty', edges: [] },
  { shape: 'edge', edges: [[0, 1]] },
  { shape: 'two-edge star', edges: [[0, 1], [0, 2]] },
  { shape: 'three-edge star', edges: [[0, 1], [0, 2], [0, 3]] },
  { shape: 'triangle', edges: [[0, 1], [0, 2], [1, 2]] },
];

function hasHeavySquare(edges) {
  const neighbors = neighborMasks(edges, order);
  for (const [a, b] of heavyEdges) {
    for (let bits = neighbors[a] & ~(1 << b); bits !== 0; bits &= bits - 1) {
      const other = 31 - Math.clz32(bits & -bits);
      if ((neighbors[other] & neighbors[b]) & ~(1 << a)) return true;
    }
  }
  return false;
}

function hasSafeMatchingIfStrict(edges) {
  const adjacent = Array.from({ length: order }, () => []);
  for (const [index, [a, b]] of edges.entries()) {
    adjacent[a].push([b, index]);
    adjacent[b].push([a, index]);
  }
  function hasNoPhysicalBridge(matching) {
    const discovered = Array(order).fill(-1);
    let time = 0;
    let bridge = false;
    function visit(vertex, parentEdge) {
      const entry = time++;
      discovered[vertex] = entry;
      let low = entry;
      for (const [other, edge] of adjacent[vertex]) {
        const isUnit = edge >= heavyEdges.length;
        const isSelected = Boolean(matching & (1 << edge));
        if (edge === parentEdge || (isUnit && isSelected)) continue;
        if (discovered[other] < 0) {
          const childLow = visit(other, edge);
          if (childLow > entry && (isUnit || isSelected)) bridge = true;
          low = Math.min(low, childLow);
        } else {
          low = Math.min(low, discovered[other]);
        }
      }
      return low;
    }
    for (let vertex = 0; vertex < order; vertex++) {
      if (discovered[vertex] < 0) visit(vertex, -1);
      if (bridge) return false;
    }
    return true;
  }
  function search(remaining, matching, units) {
    if (remaining === 0) {
      // In a strict four-graph three unit types suffice. Otherwise test
      // 3-graph normality exactly: only a physical bridge can fail it.
      return units <= 3 || hasNoPhysicalBridge(matching);
    }
    const firstBit = remaining & -remaining;
    const first = 31 - Math.clz32(firstBit);
    for (const [other, edge] of adjacent[first]) {
      const bit = 1 << other;
      if ((remaining & bit) && search(remaining ^ firstBit ^ bit, matching | (1 << edge),
        units + Number(edge >= heavyEdges.length))) return true;
    }
    return false;
  }
  return search(allVertices, 0, 0);
}

const counts = [];
for (const layout of highGraphs) {
  const { shape, edges } = layout;
  const tally = { shape, generated: 0, noHeavySquare: 0 };
  counts.push(tally);
  const highEdges = edges.map(([a, b]) => [a + 10, b + 10]);
  const highDemand = Array(4).fill(4);
  const highNeighbors = Array.from({ length: 4 }, () => []);
  for (const [a, b] of edges) {
    highDemand[a]--;
    highDemand[b]--;
    highNeighbors[a].push(b);
    highNeighbors[b].push(a);
  }
  const highOrder = high.toSorted((a, b) => highDemand[b] - highDemand[a]);
  // Stub totals give 2 + |E(high)| ordinary-side unit types.
  for (const representative of ordinaryGraphs[2 + edges.length]) {
    const ordinaryEdges = representative.map((edge) => ordinaryTypes[edge]);
    const available = Array(10).fill(2);
    const oldNeighbors = neighborMasks(ordinaryEdges, 10);
    for (const [a, b] of ordinaryEdges) {
      available[a]--;
      available[b]--;
    }
    const assigned = Array(4).fill(0);
    function assign(at, cross) {
      if (at === highOrder.length) {
        tally.generated++;
        const support = [...heavyEdges, ...ordinaryEdges, ...highEdges, ...cross];
        if (hasHeavySquare(support)) return;
        tally.noHeavySquare++;
        assert.ok(hasSafeMatchingIfStrict(support), JSON.stringify(support));
        return;
      }
      const vertex = highOrder[at];
      for (const neighbors of combinations(10, highDemand[vertex])) {
        const mask = neighbors.reduce((bits, v) => bits | (1 << v), 0);
        // A high vertex cannot touch both ends of one doubled pair.
        if (neighbors.some((v) => available[v] === 0 || (mask & (1 << (v ^ 1))))) continue;
        // Both shortcuts would create a four-cycle with a doubled type.
        if (neighbors.some((v) => oldNeighbors[v ^ 1] & mask)) continue;
        if (neighbors.some((v) => highNeighbors[vertex].some((w) => assigned[w] & (1 << (v ^ 1))))) continue;
        assigned[vertex] = mask;
        for (const v of neighbors) available[v]--;
        assign(at + 1, [...cross, ...neighbors.map((v) => [v, vertex + 10])]);
        for (const v of neighbors) available[v]++;
        assigned[vertex] = 0;
      }
    }
    assign(0, []);
  }
}

assert.deepEqual(ordinaryGraphs.map((shapes) => shapes.length), [1, 1, 4, 11, 37, 88]);
assert.deepEqual(counts, [
  { shape: 'empty', generated: 10368, noHeavySquare: 5184 },
  { shape: 'edge', generated: 1808, noHeavySquare: 1376 },
  { shape: 'two-edge star', generated: 1513, noHeavySquare: 1126 },
  { shape: 'three-edge star', generated: 3258, noHeavySquare: 2235 },
  { shape: 'triangle', generated: 2049, noHeavySquare: 1248 },
]);
console.table(counts);
