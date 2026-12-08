import assert from 'node:assert/strict';

// Strict, one-factorable six-regular witness for local boundary exchanges.
// A two-exchange route from the specified certificate must start without
// either of its two half rows.
const edges = [
  [0,1], [12,13], [0,12], [1,2], [13,14], [1,17],
  [2,3], [14,15], [2,21], [3,4], [15,16], [3,15],
  [4,5], [16,17], [4,19], [5,6], [17,18], [5,22],
  [6,7], [18,19], [6,18], [7,8], [19,20], [7,14],
  [8,9], [20,21], [8,23], [9,10], [21,22], [9,13],
  [10,11], [22,23], [10,16], [11,0], [23,12], [11,20],
];
const weights = [
  1, 1, 4, 3, 2, 2, 1, 2, 2, 3, 2, 2,
  2, 3, 1, 2, 1, 2, 2, 3, 2, 2, 2, 2,
  1, 2, 3, 2, 2, 3, 3, 2, 1, 1, 1, 2,
];
const rows = [
  1720727809, 1359286502, 1132561038, 215108865, 244975361, 474289233,
  409044739, 214025297, 244974220, 17711334, 1359287408, 539549808,
];
const onefold = [
  1132562179, 1359286502, 215108865, 211435748, 638333009, 409044504,
];
const order = 24;
const u = 0;
const v = 12;
const ports = [11, 1, 23, 13];
const shore = [...Array(order).keys()].filter((vertex) => vertex !== u && vertex !== v);
const shoreEdges = edges.filter((edge) => !edge.includes(u) && !edge.includes(v));

function adjacency(edgeList, order) {
  const result = Array.from({ length: order }, () => []);
  for (const [index, [a, b]] of edgeList.entries()) {
    result[a].push([b, index]);
    result[b].push([a, index]);
  }
  return result;
}

const graph = adjacency(edges, order);
assert.ok(graph.every((neighbors) => neighbors.length === 3));
assert.ok(graph.every((neighbors) => neighbors.reduce((sum, [, edge]) => sum + weights[edge], 0) === 6));
assert.equal(Math.min(...weights), 1);
assert.equal(weights[edges.findIndex((edge) => edge.includes(u) && edge.includes(v))], 4);
for (const [small, expected] of [[u, ports.slice(0, 2)], [v, ports.slice(2)]]) {
  const attachments = graph[small].filter(([neighbor]) => neighbor !== u && neighbor !== v);
  assert.deepEqual(attachments.map(([neighbor]) => neighbor).sort((a, b) => a - b), [...expected].sort((a, b) => a - b));
  assert.ok(attachments.every(([, edge]) => weights[edge] === 1));
}
assert.equal(edges.length - order + 1, 13);

for (const [vertex, neighbors] of graph.entries()) {
  const near = new Set([vertex, ...neighbors.map(([neighbor]) => neighbor)]);
  for (const [neighbor] of neighbors) {
    for (const [next] of graph[neighbor]) {
      if (next === vertex) continue;
      assert.ok(!near.has(next), 'The simple support must have no triangles or four-cycles');
      near.add(next);
    }
  }
}

const shoreGraph = adjacency(shoreEdges, order);
const colors = new Map([[shore[0], 0]]);
const todo = [shore[0]];
let nonbipartite = false;
for (const vertex of todo) {
  for (const [next] of shoreGraph[vertex]) {
    if (!colors.has(next)) {
      colors.set(next, 1 - colors.get(vertex));
      todo.push(next);
    } else if (colors.get(next) === colors.get(vertex)) {
      nonbipartite = true;
    }
  }
}
assert.equal(colors.size, shore.length);
assert.ok(nonbipartite);

function minCuts() {
  // Gray-code traversal takes one side of every complementary pair.
  let selected = 0;
  let size = 0;
  let capacity = 0;
  let minimumOdd = Infinity;
  let minimumEven = Infinity;
  for (let index = 1; index < 1 << (order - 1); index++) {
    const flip = 31 - Math.clz32(index & -index);
    const oldSide = (selected >> flip) & 1;
    for (const [neighbor, edge] of graph[flip]) {
      const otherSide = (selected >> neighbor) & 1;
      capacity += (oldSide === otherSide ? 1 : -1) * weights[edge];
    }
    selected ^= 1 << flip;
    size += oldSide ? -1 : 1;
    if (size % 2 === 1 && size >= 3 && size <= order - 3) {
      minimumOdd = Math.min(minimumOdd, capacity);
    } else if (size % 2 === 0 && size >= 4 && size <= order - 4) {
      minimumEven = Math.min(minimumEven, capacity);
    }
  }
  return { minimumOdd, minimumEven };
}

const cuts = minCuts();
assert.deepEqual(cuts, { minimumOdd: 8, minimumEven: 8 });

function supportComponents(remaining) {
  const neighbors = graph.map((row) => row.reduce((mask, [vertex]) => mask | (1 << vertex), 0));
  const sizes = [];
  while (remaining) {
    let frontier = remaining & -remaining;
    remaining ^= frontier;
    let size = 0;
    while (frontier) {
      const bit = frontier & -frontier;
      frontier ^= bit;
      const more = neighbors[31 - Math.clz32(bit)] & remaining;
      remaining ^= more;
      frontier |= more;
      size++;
    }
    sizes.push(size);
  }
  return sizes;
}

const fullVertexSet = (1 << order) - 1;
for (let a = 0; a < order; a++) {
  for (let b = a + 1; b < order; b++) {
    for (let c = b + 1; c < order; c++) {
      const components = supportComponents(fullVertexSet ^ (1 << a) ^ (1 << b) ^ (1 << c));
      assert.ok(components.length === 1 || (components.length === 2 && components.includes(1)));
    }
  }
}

const incident = shoreGraph.map((neighbors) => neighbors.reduce((mask, [, edge]) => mask | (1 << edge), 0));
const edgeNeighbors = shoreEdges.map(([a, b]) => incident[a] | incident[b]);
const flag = (row) => ports.reduce((mask, vertex, index) => row & incident[vertex] ? mask : mask | (1 << index), 0);
const flags = (rowSet) => rowSet.map(flag).sort((a, b) => a - b);

function assertCoverage(rowSet, scale, expectedFlags) {
  if (expectedFlags) assert.deepEqual(flags(rowSet), expectedFlags);
  for (const row of rowSet) {
    for (const vertex of shore) {
      const edgesAtVertex = row & incident[vertex];
      assert.equal(edgesAtVertex & (edgesAtVertex - 1), 0);
      if (!ports.includes(vertex)) assert.notEqual(edgesAtVertex, 0);
    }
  }
  for (const [index, edge] of shoreEdges.entries()) {
    const uses = rowSet.filter((row) => row & (1 << index)).length;
    assert.equal(uses, scale * weights[edges.indexOf(edge)]);
  }
  for (const [index] of ports.entries()) {
    assert.equal(rowSet.filter((row) => flag(row) & (1 << index)).length, scale);
  }
}

assertCoverage(rows, 2, [0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 10, 15]);
assertCoverage(onefold, 1, [0, 0, 0, 0, 5, 10]);

const empty = rows.filter((row) => flag(row) === 0);
assert.equal(empty.reduce((union, row) => union | row, 0), 2 ** shoreEdges.length - 1);
const basis = new Map();
for (const initial of empty) {
  let row = initial;
  while (row !== 0) {
    const pivot = 31 - Math.clz32(row);
    if (!basis.has(pivot)) {
      basis.set(pivot, row);
      break;
    }
    row ^= basis.get(pivot);
  }
}
assert.equal(basis.size, 9);

function components(difference) {
  const result = [];
  while (difference) {
    let frontier = difference & -difference;
    let component = frontier;
    while (frontier) {
      const bit = frontier & -frontier;
      frontier ^= bit;
      const more = edgeNeighbors[31 - Math.clz32(bit)] & difference & ~component;
      component |= more;
      frontier |= more;
    }
    difference ^= component;
    result.push(component);
  }
  return result;
}

const full = rows.find((row) => flag(row) === 15);
for (const row of empty) {
  const endpointPairs = components(row ^ full).map((cycle) => flag(row ^ cycle))
    .filter((endpoints) => endpoints !== 0).sort((a, b) => a - b);
  assert.deepEqual(endpointPairs, [3, 12]);
}

function admissible(rowSet) {
  return rowSet.every((row) => [0, 5, 6, 9, 10].includes(flag(row)));
}

function* pairExchanges(rowSet, first, second) {
  const chunks = components(rowSet[first] ^ rowSet[second]);
  for (let subset = 1; subset < 1 << chunks.length; subset++) {
    const move = chunks.reduce((mask, chunk, index) => subset & (1 << index) ? mask | chunk : mask, 0);
    const after = [...rowSet];
    after[first] ^= move;
    after[second] ^= move;
    yield after;
  }
}

const firstStates = new Set();
const halfFirst = new Map();
const twoTerminals = new Set([5, 10]);
for (let i = 0; i < rows.length; i++) {
  for (let j = i + 1; j < rows.length; j++) {
    for (const after of pairExchanges(rows, i, j)) {
      assert.ok(!admissible(after));
      const key = [...after].sort((a, b) => a - b).join(',');
      firstStates.add(key);
      if (twoTerminals.has(flag(rows[i])) || twoTerminals.has(flag(rows[j]))) halfFirst.set(key, after);
    }
  }
}
let halfFirstSecondMoves = 0;
for (const rowSet of halfFirst.values()) {
  for (let i = 0; i < rowSet.length; i++) {
    for (let j = i + 1; j < rowSet.length; j++) {
      for (const after of pairExchanges(rowSet, i, j)) {
        halfFirstSecondMoves++;
        assert.ok(!admissible(after));
      }
    }
  }
}

const exchanges = [[1132561038,215108865,1421],[1132562179,539549808,33571699]];
const after = [...rows];
for (const [first, second, exchange] of exchanges) {
  const i = after.indexOf(first);
  const j = after.indexOf(second);
  assert.ok(i >= 0 && j >= 0 && i !== j);
  assert.ok(components(first ^ second).includes(exchange));
  after[i] ^= exchange;
  after[j] ^= exchange;
}
assert.ok(admissible(after));
assertCoverage(after, 2);
assert.equal(firstStates.size, 29);
assert.equal(halfFirst.size, 10);
assert.equal(halfFirstSecondMoves, 1234);
assert.deepEqual(flags(after), [0, 0, 0, 0, 0, 0, 0, 0, 5, 5, 10, 10]);
console.log({
  ...cuts, emptyRank: basis.size, firstStates: firstStates.size, halfFirstStates: halfFirst.size,
  halfFirstSecondMoves, finalFlags: flags(after), exchanges,
});
