import assert from 'node:assert/strict';

// A strict dimension-13 four-graph with two unsplit vertices s,t.
// Its simple bipartite core has no proper s-t path of length ≤4.
const coreOrder = 12;
const [s, w, t, z] = [0, 1, 6, 7];
const X = [8, 9, 10, 11];
const Y = [2, 3, 4, 5];
const core = [];
const group = Array(coreOrder).fill(0);
for (let i = 0; i < 4; i++) {
  core.push([s, X[i]], [w, X[i]], [t, Y[i]], [z, Y[i]], [X[i], Y[i]], [X[i], Y[(i + 1) % 4]]);
  group[X[i]] = (1 << s) | (1 << Y[i]);
  group[Y[i]] = (1 << t) | (1 << X[(i + 3) % 4]);
}
group[w] = (1 << X[0]) | (1 << X[1]);
group[z] = (1 << Y[0]) | (1 << Y[1]);
let order = coreOrder;
const split = [...Array(coreOrder).keys()].map((vertex) => group[vertex] ? order++ : vertex);
const edges = core.map(([u, v]) => [
  group[u] & (1 << v) ? split[u] : u,
  group[v] & (1 << u) ? split[v] : v,
  1,
]);
for (const [vertex, second] of split.entries()) {
  if (vertex !== second) edges.push([vertex, second, 2]);
}

function adjacency(order, edges) {
  const graph = Array.from({ length: order }, () => []);
  for (const [i, [u, v, weight]] of edges.entries()) {
    graph[u].push([v, i, weight]);
    graph[v].push([u, i, weight]);
  }
  return graph;
}

function pop(mask) {
  let result = 0;
  for (; mask; mask &= mask - 1) result++;
  return result;
}

const quotient = adjacency(coreOrder, core);
assert.ok(quotient.every((neighbors) => neighbors.length === 4));
assert.ok(core.every(([u, v]) => (u < 6) !== (v < 6)));
for (let shore = 1; shore < (1 << (coreOrder - 1)); shore++) {
  const size = pop(shore);
  if (size < 2 || size > coreOrder - 2) continue;
  assert.ok(core.filter(([u, v]) => ((shore >> u) ^ (shore >> v)) & 1).length >= 6);
}

const graph = adjacency(order, edges);
assert.equal(order, 22);
assert.equal(edges.length - order + 1, 13);
assert.ok(graph.every((neighbors) => neighbors.reduce((sum, [, , weight]) => sum + weight, 0) === 4));
const colors = Array(order).fill(-1);
colors[0] = 0;
const queue = [0];
let oddCycle = false;
for (const vertex of queue) {
  for (const [neighbor] of graph[vertex]) {
    if (colors[neighbor] === -1) {
      colors[neighbor] = 1 - colors[vertex];
      queue.push(neighbor);
    } else if (colors[neighbor] === colors[vertex]) {
      oddCycle = true;
    }
  }
}
assert.equal(queue.length, order);
assert.ok(oddCycle);

let shore = 0;
let size = 0;
let capacity = 0;
let types = 0;
let minOdd = Infinity;
let minWideEven = Infinity;
for (let step = 1; step < (1 << (order - 1)); step++) {
  const flip = 31 - Math.clz32(step & -step);
  const previous = Boolean(shore & (1 << flip));
  for (const [neighbor, , weight] of graph[flip]) {
    const change = previous === Boolean(shore & (1 << neighbor)) ? 1 : -1;
    capacity += change * weight;
    types += change;
  }
  shore ^= 1 << flip;
  size += previous ? -1 : 1;
  if (size >= 2 && size <= order - 2) assert.ok(types >= 4);
  if (size === 3 || size === order - 3) assert.ok(types >= 5);
  if (size % 2 === 1 && size >= 3 && size <= order - 3) minOdd = Math.min(minOdd, capacity);
  if (size % 2 === 0 && size >= 4 && size <= order - 4) minWideEven = Math.min(minWideEven, capacity);
}
assert.deepEqual([minOdd, minWideEven], [6, 6]);

const vertexMask = (1 << order) - 1;
const neighbors = graph.map((list) => list.reduce((bits, [vertex]) => bits | (1 << vertex), 0));
function componentOrders(remaining) {
  const result = [];
  while (remaining) {
    let pending = remaining & -remaining;
    let size = 0;
    remaining ^= pending;
    while (pending) {
      const bit = pending & -pending;
      pending ^= bit;
      const more = neighbors[31 - Math.clz32(bit)] & remaining;
      pending |= more;
      remaining ^= more;
      size++;
    }
    result.push(size);
  }
  return result;
}
for (let i = 0; i < order; i++) {
  for (let j = i + 1; j < order; j++) {
    assert.ok(pop((neighbors[i] | neighbors[j]) & ~(1 << i | 1 << j)) >= 4);
    for (let k = j + 1; k < order; k++) {
      const components = componentOrders(vertexMask ^ (1 << i) ^ (1 << j) ^ (1 << k));
      assert.ok(components.length === 1 || (components.length === 2 && components.includes(1)));
    }
  }
}

function perfectMatchings(remaining) {
  if (!remaining) return [[]];
  const bit = remaining & -remaining;
  const first = 31 - Math.clz32(bit);
  const result = [];
  for (const [neighbor, edge] of graph[first]) {
    const next = 1 << neighbor;
    if (!(remaining & next)) continue;
    for (const residual of perfectMatchings(remaining ^ bit ^ next)) result.push([edge, ...residual]);
  }
  return result;
}

function isSafe(row) {
  const remaining = edges.map(([, , weight], edge) => weight - Number(row.includes(edge)));
  for (const [edge, [source, target]] of edges.entries()) {
    if (remaining[edge] !== 1) continue;
    const reached = new Set([source]);
    const work = [source];
    for (const vertex of work) {
      for (const [next, type] of graph[vertex]) {
        if (type === edge || remaining[type] === 0 || reached.has(next)) continue;
        reached.add(next);
        work.push(next);
      }
    }
    if (!reached.has(target)) return false;
  }
  return true;
}

const rows = perfectMatchings(vertexMask);
const lightCount = (row) => row.filter((edge) => edges[edge][2] === 1).length;
const minimum = Math.min(...rows.map(lightCount));
const minimizing = rows.filter((row) => lightCount(row) === minimum);
const safe = minimizing.filter(isSafe);
assert.deepEqual([rows.length, minimum, minimizing.length, safe.length], [56, 5, 16, 16]);

const onefold = [
  [0, 13, 25, 10, 16, 28, 8, 29, 1, 11, 33],
  [6, 19, 25, 26, 27, 22, 20, 29, 30, 7, 32],
  [12, 24, 3, 26, 27, 21, 2, 30, 31, 17, 33],
  [18, 24, 4, 9, 15, 28, 14, 5, 31, 32, 23],
];
const usage = Array(edges.length).fill(0);
for (const row of onefold) {
  const endpoints = row.flatMap((edge) => edges[edge].slice(0, 2));
  assert.ok(endpoints.length === order && new Set(endpoints).size === order);
  for (const edge of row) usage[edge]++;
}
assert.deepEqual(usage, edges.map(([, , weight]) => weight));
console.log({
  order, minOdd, minWideEven, perfectMatchings: rows.length, minimumLight: minimum,
  safeMinimum: safe.length, safeExample: safe[0], onefold,
});
