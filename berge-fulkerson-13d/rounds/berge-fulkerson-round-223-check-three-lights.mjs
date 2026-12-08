import assert from 'node:assert/strict';

// Strict degree-six graph with a two-point four-edge cut.
// a,b need unit edges, and their five common neighbors p_i lie in
// different heavy pairs p_iq_i. A two-light matching would have to use uv
// and match a,b to distinct p_i, stranding the corresponding q_i.
const [u, v, a, b, s, t] = [0, 1, 2, 3, 14, 15];
const p = [4, 5, 6, 7, 8];
const q = [9, 10, 11, 12, 13];
const edges = [[u, v, 4], [u, a, 1], [u, b, 1], [v, q[0], 1], [v, q[1], 1], [s, t, 3]];
for (const [i, vertex] of p.entries()) {
  edges.push([vertex, q[i], 4], [a, vertex, 1], [b, vertex, 1]);
}
const cycle = [s, q[2], t, q[3], q[4]];
for (const [i, vertex] of cycle.entries()) edges.push([vertex, cycle[(i + 1) % cycle.length], 1]);
edges.push([s, q[0], 1], [t, q[1], 1]);

const order = 16;
const vertices = [...Array(order).keys()];
const all = (1 << order) - 1;
const graph = Array.from({ length: order }, () => []);
for (const [index, [x, y, weight]] of edges.entries()) {
  graph[x].push([y, index, weight]);
  graph[y].push([x, index, weight]);
}
assert.ok(graph.every((neighbors) => neighbors.length >= 3));
assert.ok(graph.every((neighbors) => neighbors.reduce((sum, [, , weight]) => sum + weight, 0) === 6));
assert.ok(graph[u].length === 3 && graph[v].length === 3);
assert.ok(graph[a].every(([neighbor]) => neighbor !== q[0] && neighbor !== q[1]));
assert.ok(graph[b].every(([neighbor]) => neighbor !== q[0] && neighbor !== q[1]));

function pop(mask) {
  let result = 0;
  for (; mask; mask &= mask - 1) result++;
  return result;
}

const neighborMasks = graph.map((neighbors) => neighbors.reduce((mask, [neighbor]) => mask | (1 << neighbor), 0));

function componentOrders(vertices) {
  const orders = [];
  while (vertices) {
    let frontier = vertices & -vertices;
    vertices ^= frontier;
    let size = 0;
    while (frontier) {
      const bit = frontier & -frontier;
      frontier ^= bit;
      const added = neighborMasks[31 - Math.clz32(bit)] & vertices;
      vertices ^= added;
      frontier |= added;
      size++;
    }
    orders.push(size);
  }
  return orders;
}

assert.deepEqual(componentOrders(all), [order]);
assert.ok(neighborMasks[s] & (1 << t));
assert.ok(neighborMasks[s] & (1 << q[2]));
assert.ok(neighborMasks[t] & (1 << q[2]));
// Strictness is checked below. Connectedness and the displayed triangle
// give full row rank of the unsigned vertex-edge incidence matrix.
assert.equal(edges.length - order + 1, 13);

for (let i = 0; i < order; i++) {
  for (let j = i + 1; j < order; j++) {
    const outside = (neighborMasks[i] | neighborMasks[j]) & ~(1 << i | 1 << j);
    assert.ok(pop(outside) >= 4);
    for (let k = j + 1; k < order; k++) {
      const components = componentOrders(all ^ (1 << i) ^ (1 << j) ^ (1 << k));
      assert.ok(components.length === 1 || (components.length === 2 && components.includes(1)));
    }
  }
}

const oddCuts = [];
let minOdd = Infinity;
let minWideEven = Infinity;
let minType = Infinity;
let minTriple = Infinity;
for (let shore = 1; shore < (1 << (order - 1)); shore++) {
  const size = pop(shore);
  let cut = 0;
  let weight = 0;
  for (const [index, [x, y, capacity]] of edges.entries()) {
    if (!(((shore >> x) ^ (shore >> y)) & 1)) continue;
    cut |= 1 << index;
    weight += capacity;
  }
  if (size >= 2 && size <= order - 2) minType = Math.min(minType, pop(cut));
  if (size === 3 || size === order - 3) minTriple = Math.min(minTriple, pop(cut));
  if (size % 2 === 1 && size >= 3 && size <= order - 3) {
    oddCuts.push({ cut, weight });
    minOdd = Math.min(minOdd, weight);
  }
  if (size % 2 === 0 && size >= 4 && size <= order - 4) minWideEven = Math.min(minWideEven, weight);
}
assert.deepEqual({ minOdd, minWideEven, minType, minTriple }, {
  minOdd: 8, minWideEven: 6, minType: 4, minTriple: 5,
});

function perfectMatchings(unmatched) {
  if (unmatched === 0) return [0];
  const bit = unmatched & -unmatched;
  const vertex = 31 - Math.clz32(bit);
  const result = [];
  for (const [neighbor, edge] of graph[vertex]) {
    const next = 1 << neighbor;
    if (!(unmatched & next)) continue;
    for (const rest of perfectMatchings(unmatched ^ bit ^ next)) result.push(rest | (1 << edge));
  }
  return result;
}

const lightTypes = edges.reduce((mask, [, , weight], index) => weight === 1 ? mask | (1 << index) : mask, 0);
const matchings = perfectMatchings(all);
const minimumLight = Math.min(...matchings.map((matching) => pop(matching & lightTypes)));
const threeLight = matchings.filter((matching) => pop(matching & lightTypes) === 3);
const safeThreeLight = threeLight.filter((matching) => {
  return oddCuts.every(({ cut, weight }) => weight - pop(cut & matching) >= 5);
});
assert.deepEqual([matchings.length, minimumLight, threeLight.length, safeThreeLight.length], [22, 3, 6, 6]);

const onefold = [
  [1, 3, 5, 8, 9, 12, 15, 18],
  [2, 4, 5, 6, 10, 12, 15, 18],
  [0, 5, 6, 9, 12, 16, 20, 24],
  [0, 6, 11, 13, 15, 18, 21, 27],
  [0, 6, 9, 14, 15, 19, 22, 25],
  [0, 7, 9, 12, 17, 18, 23, 26],
];
const usage = Array(edges.length).fill(0);
for (const row of onefold) {
  assert.equal(row.length, order / 2);
  assert.ok(matchings.includes(row.reduce((mask, edge) => mask | (1 << edge), 0)));
  for (const edge of row) usage[edge]++;
}
assert.deepEqual(usage, edges.map(([, , weight]) => weight));
assert.ok(safeThreeLight.includes(onefold[2].reduce((mask, edge) => mask | (1 << edge), 0)));
console.log({
  order, coneDimension: edges.length - vertices.length + 1, minOdd, minWideEven, minType, minTriple,
  perfectMatchings: matchings.length, minimumLight, safeThreeLight: safeThreeLight.length,
  safeExample: onefold[2], onefold,
});
