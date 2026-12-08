import assert from "node:assert/strict";

// Edge types and their physical multiplicities. The 4-cut isolates u,v.
const edges = [[0,2],[0,10],[1,3],[2,12],[0,6],[1,4],[4,10],[4,6],[5,9],[3,12],[6,9],[7,13],[8,1],[8,10],[9,11],[3,7],[11,2],[11,7],[12,5],[8,13],[5,13]];
const multiplicities = [2,1,2,1,1,1,2,1,1,1,2,1,1,1,1,1,1,2,2,2,1];
const [u, v] = [11,7];
const n = 14;
const r = 4;
const all = (1 << n) - 1;
const bit = (mask, i) => (mask >> i) & 1;
const pop = (mask) => {
  let count = 0;
  for (; mask !== 0; mask &= mask - 1) count++;
  return count;
};
const degree = Array(n).fill(0);
edges.forEach(([a, b], i) => {
  degree[a] += multiplicities[i];
  degree[b] += multiplicities[i];
});
assert(degree.every((d) => d === r));
let minOdd = Infinity;
let minWideEven = Infinity;
for (let set = 1; set < all; set++) {
  const size = pop(set);
  const capacity = edges.reduce(
    (sum, [a, b], i) => sum + (bit(set, a) ^ bit(set, b)) * multiplicities[i],
    0,
  );
  if (size % 2 === 1 && size >= 3 && size <= n - 3) {
    minOdd = Math.min(minOdd, capacity);
  } else if (size % 2 === 0) {
    assert(capacity >= 4);
    if (size >= 4 && size <= n - 4) minWideEven = Math.min(minWideEven, capacity);
  }
}
assert.equal(minOdd, 6);
assert.equal(minWideEven, 6);

const small = (a) => a === u || a === v;
const verticesA = Array.from({ length: n }, (_, i) => i).filter((i) => !small(i));
const shoreEdges = edges.flatMap(([a, b], i) =>
  small(a) || small(b) ? [] : [[a, b, multiplicities[i]]],
);
const seam = edges.findIndex(([a, b]) => small(a) && small(b));
assert.equal(multiplicities[seam], r - 2);
const ports = [u, v].flatMap((s) =>
  edges.flatMap(([a, b], i) => {
    if (a !== s && b !== s) return [];
    const endpoint = a === s ? b : a;
    if (small(endpoint)) return [];
    assert.equal(multiplicities[i], 1);
    return [endpoint];
  }),
);
assert.equal(new Set(ports).size, 4);
assert(shoreEdges.every(([a, b]) =>
  !(ports.slice(0, 2).includes(a) && ports.slice(2).includes(b)) &&
  !(ports.slice(0, 2).includes(b) && ports.slice(2).includes(a)),
));

const rows = [[25669,0],[38433,0],[36417,0],[12421,5],[16782,0],[25634,10],[16732,0],[10320,15]];
const blanks = [];
const edgeUses = Array(shoreEdges.length).fill(0);
const portUses = Array(ports.length).fill(0);
for (const [row, flags] of rows) {
  const load = Array(n).fill(0);
  shoreEdges.forEach(([a, b], i) => {
    if (!bit(row, i)) return;
    load[a]++;
    load[b]++;
    edgeUses[i]++;
  });
  ports.forEach((vertex, i) => {
    if (!bit(flags, i)) return;
    load[vertex]++;
    portUses[i]++;
  });
  assert(verticesA.every((a) => load[a] === 1));
  if (flags === 0) blanks.push(row);
}
assert.equal(rows.length, 2 * r);
assert.deepEqual(rows.map(([, flag]) => flag).sort((a, b) => a - b), [0, 0, 0, 0, 0, 5, 10, 15]);
assert.deepEqual(edgeUses, shoreEdges.map(([, , w]) => 2 * w));
assert.deepEqual(portUses, [2, 2, 2, 2]);
assert.equal(blanks.reduce((sum, row) => sum | row, 0), (1 << shoreEdges.length) - 1);
const basis = new Map();
for (let mask of blanks) {
  while (mask !== 0) {
    const pivot = Math.floor(Math.log2(mask));
    if (!basis.has(pivot)) {
      basis.set(pivot, mask);
      break;
    }
    mask ^= basis.get(pivot);
  }
}
assert.equal(basis.size, 2 * r - 3);

const color = new Map([[verticesA[0], 0]]);
const queue = [verticesA[0]];
let nonbipartite = false;
for (const a of queue) {
  for (const [x, y] of shoreEdges) {
    if (x !== a && y !== a) continue;
    const b = x === a ? y : x;
    if (!color.has(b)) {
      color.set(b, 1 - color.get(a));
      queue.push(b);
    } else if (color.get(a) === color.get(b)) {
      nonbipartite = true;
    }
  }
}
assert.equal(queue.length, verticesA.length);
assert(nonbipartite);
assert.equal(edges.length - n + 1, 2 * r);

const onefold = [
  [11, 9, 16, 1, 8, 12, 7],
  [19, 18, 17, 6, 10, 2, 0],
  [19, 18, 17, 6, 10, 2, 0],
  [20, 3, 14, 13, 15, 4, 5],
];
assert.equal(onefold.length, r);
const counts = Array(edges.length).fill(0);
for (const matching of onefold) {
  const used = matching.flatMap((i) => edges[i]);
  assert.equal(used.length, n);
  assert.equal(new Set(used).size, n);
  for (const i of matching) counts[i]++;
}
assert.deepEqual(counts, multiplicities);

function components(difference) {
  const chunks = [];
  while (difference) {
    let mask = difference & -difference;
    let previous;
    do {
      previous = mask;
      const reached = new Set();
      shoreEdges.forEach(([a, b], i) => {
        if (bit(mask, i)) {
          reached.add(a);
          reached.add(b);
        }
      });
      shoreEdges.forEach(([a, b], i) => {
        if (bit(difference, i) && (reached.has(a) || reached.has(b))) mask |= 1 << i;
      });
    } while (mask !== previous);
    difference ^= mask;
    chunks.push(mask);
  }
  return chunks;
}

function rowFlags(row) {
  const covered = shoreEdges.flatMap(([a, b], i) => bit(row, i) ? [a, b] : []);
  assert.equal(covered.length, new Set(covered).size);
  assert(verticesA.every((a) => covered.includes(a) || ports.includes(a)));
  return ports.reduce((flags, a, i) => covered.includes(a) ? flags : flags | (1 << i), 0);
}
const full = rows.find(([, flags]) => flags === 15)[0];
for (const blank of blanks) {
  const endpointPairs = components(full ^ blank)
    .map((mask) => rowFlags(blank ^ mask))
    .filter((flags) => flags !== 0);
  assert.deepEqual(endpointPairs.sort((a, b) => a - b), [3, 12]);
}

const state = rows.map(([row]) => row);
const exchanges = [[10320, 16732, 18436], [24660, 36417, 1041], [2392, 35408, 520]];
for (const [a, b, mask] of exchanges) {
  const i = state.indexOf(a);
  const j = state.indexOf(b);
  assert(i >= 0 && j >= 0 && i !== j);
  assert(components(a ^ b).includes(mask));
  state[i] ^= mask;
  state[j] ^= mask;
  state.forEach(rowFlags);
}
assert.deepEqual(state.map(rowFlags).sort((a, b) => a - b), [0, 0, 0, 0, 5, 6, 9, 10]);
console.log({ minOdd, minWideEven, blankRank: basis.size, onefold, exchanges });
