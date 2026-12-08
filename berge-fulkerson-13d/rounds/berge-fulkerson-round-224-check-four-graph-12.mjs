import assert from 'node:assert/strict';

// Strict 12-vertex four-graphs with six vertices of simple degree four.
// Ordinary vertices 0..5 are paired by the three doubled types.
const six = [...Array(6).keys()];
const order = 12;
const allVertices = (1 << order) - 1;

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

function bitCount(bits) {
  let count = 0;
  while (bits !== 0) {
    bits &= bits - 1;
    count++;
  }
  return count;
}

const types = [...combinations(6, 2)];
const typeIndex = Array.from({ length: 6 }, () => Array(6));
for (const [index, [a, b]] of types.entries()) typeIndex[a][b] = typeIndex[b][a] = index;
const highRelabelings = [...permutations(six)]
  .map((labels) => types.map(([a, b]) => typeIndex[labels[a]][labels[b]]));
const ordinaryRelabelings = [...permutations([0, 1, 2])].flatMap((pairs) => {
  return Array.from({ length: 8 }, (_, flips) => {
    const vertex = (v) => 2 * pairs[v >> 1] + ((v & 1) ^ ((flips >> (v >> 1)) & 1));
    return types.map(([a, b]) => typeIndex[vertex(a)][vertex(b)]);
  });
});
const heavyTypes = types.reduce((bits, [a, b], i) => (a ^ 1) === b ? bits | (1 << i) : bits, 0);

function canonical(mask, relabelings) {
  return relabelings.every((mapping) => {
    let image = 0;
    for (let bits = mask; bits !== 0; bits &= bits - 1) {
      const first = 31 - Math.clz32(bits & -bits);
      image |= 1 << mapping[first];
    }
    return image >= mask;
  });
}

function graph(mask) {
  const edges = types.filter((_, index) => mask & (1 << index));
  const degrees = Array(6).fill(0);
  for (const [a, b] of edges) {
    degrees[a]++;
    degrees[b]++;
  }
  return { edges, degrees };
}

function hasMatching(edges, vertices) {
  if (vertices === 0) return true;
  const firstBit = vertices & -vertices;
  const first = 31 - Math.clz32(firstBit);
  return edges.some(([a, b]) => {
    const other = a === first ? b : b === first ? a : -1;
    return other >= 0 && (vertices & (1 << other))
      && hasMatching(edges, vertices ^ firstBit ^ (1 << other));
  });
}

const highGraphs = [];
const ordinaryGraphs = Array.from({ length: 10 }, () => []);
for (let mask = 0; mask < (1 << types.length); mask++) {
  const count = bitCount(mask);
  const candidate = graph(mask);
  // A high-side perfect matching extends by all doubled pairs and is
  // safe. A high vertex without a high neighbor would need four ordinary
  // neighbors, at most one from each of three pairs (no tight triangle).
  if (count >= 6 && candidate.degrees.every((d) => d >= 1 && d <= 4)
    && !hasMatching(candidate.edges, 63) && canonical(mask, highRelabelings)) {
    highGraphs.push(candidate);
  }
  if (count < ordinaryGraphs.length && !(mask & heavyTypes)
    && candidate.degrees.every((d) => d <= 2) && canonical(mask, ordinaryRelabelings)) {
    ordinaryGraphs[count].push(candidate);
  }
}

function shores(size) {
  return [...combinations(order, size)].map((set) => set.reduce((bits, v) => bits | (1 << v), 0));
}
const triples = shores(3);
const quintuples = shores(5);
const heavy = [[0, 1, 2], [2, 3, 2], [4, 5, 2]];

function cut(edges, shore) {
  let width = 0;
  let types = 0;
  for (const [index, [a, b, weight]] of edges.entries()) {
    if (!(((shore >> a) ^ (shore >> b)) & 1)) continue;
    width += weight;
    types |= 1 << index;
  }
  return { width, types };
}

function hasSafeMatching(edges, dangerous) {
  const adjacent = Array.from({ length: order }, () => []);
  for (const [i, [a, b]] of edges.entries()) {
    adjacent[a].push([b, i]);
    adjacent[b].push([a, i]);
  }
  function search(available, chosen) {
    if (available === 0) return dangerous.every((mask) => bitCount(mask & chosen) < 5);
    const firstBit = available & -available;
    const first = 31 - Math.clz32(firstBit);
    return adjacent[first].some(([other, edge]) => {
      const bit = 1 << other;
      return (available & bit) && search(available ^ firstBit ^ bit, chosen | (1 << edge));
    });
  }
  return search(allVertices, 0);
}

const counts = {
  highGraphs: highGraphs.length, ordinaryGraphs: ordinaryGraphs.map((items) => items.length),
  generated: 0, strict: 0,
};
for (const high of highGraphs) {
  const highEdges = high.edges.map(([a, b]) => [a + 6, b + 6, 1]);
  const needs = high.degrees.map((degree) => 4 - degree);
  const highOrder = six.toSorted((a, b) => needs[b] - needs[a]);
  // Stub balance determines this count because all remaining stubs cross.
  for (const ordinary of ordinaryGraphs[high.edges.length - 6]) {
    const ordinaryEdges = ordinary.edges.map(([a, b]) => [a, b, 1]);
    const available = ordinary.degrees.map((degree) => 2 - degree);
    function assign(at, cross) {
      if (at === highOrder.length) {
        counts.generated++;
        const edges = [...heavy, ...ordinaryEdges, ...highEdges, ...cross];
        if (triples.some((shore) => cut(edges, shore).width < 6)) return;
        const fiveCuts = quintuples.map((shore) => cut(edges, shore));
        if (fiveCuts.some(({ width }) => width < 6)) return;
        counts.strict++;
        const dangerous = fiveCuts.filter(({ width }) => width === 6).map(({ types }) => types);
        assert.ok(hasSafeMatching(edges, dangerous), JSON.stringify(edges));
        return;
      }
      const highVertex = highOrder[at];
      for (const neighbors of combinations(6, needs[highVertex])) {
        if (neighbors.some((v) => available[v] === 0 || neighbors.includes(v ^ 1))) continue;
        for (const v of neighbors) available[v]--;
        assign(at + 1, [...cross, ...neighbors.map((v) => [v, highVertex + 6, 1])]);
        for (const v of neighbors) available[v]++;
      }
    }
    assign(0, []);
  }
}

assert.deepEqual(counts, {
  highGraphs: 9, ordinaryGraphs: [1, 1, 4, 8, 12, 7, 3, 0, 0, 0],
  generated: 29430, strict: 17694,
});
console.log(counts);
