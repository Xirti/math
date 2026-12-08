import assert from "node:assert/strict";

// Vertices in A, B, C, D are 0..8, 9..10, 11..12, 13..17.
const edges = [[0,4],[0,5],[0,8],[1,3],[1,5],[1,7],[2,3],[2,4],[2,6],[3,8],[4,7],[5,6],[9,10],[11,12],[13,15],[13,17],[14,16],[14,17],[15,16],[6,9],[8,10],[7,11],[8,12],[9,16],[10,15],[11,15],[12,17],[4,13],[6,14]];
const doubleTypes = new Set([1,5,6,12,13,15,16]);
const x = edges.map((_, e) => doubleTypes.has(e) ? 2 : 1);
const rows = [[1,3,8,17,21,22,23,24,27],[1,5,6,16,19,20,25,26,27],[1,5,7,9,28,12,13,15,18],[2,4,6,10,28,12,13,15,18],[0,5,6,11,22,12,25,15,16]];
const w = [1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,1,2,1,0,1,1,1,0,1,1,0,1,0,0];
const coloring = [[1,3,8,10,20,23,13,14,17],[1,5,7,9,19,24,13,15,16],[0,4,6,28,21,22,12,15,18],[2,5,6,27,11,12,25,26,16]];
const n = 18;
const incident = Array.from({ length: n }, () => []);
for (const [i, [u, v]] of edges.entries()) {
  incident[u].push([v, i]);
  incident[v].push([u, i]);
}

function rowCounts(table) {
  const counts = edges.map(() => 0);
  for (const row of table) {
    const degree = Array(n).fill(0);
    for (const i of row) {
      const [u, v] = edges[i];
      degree[u]++;
      degree[v]++;
      counts[i]++;
    }
    assert(degree.every(d => d === 1));
  }
  return counts;
}

function cutMinima(weights, degree) {
  assert(incident.every(row => row.reduce((sum, [, i]) => sum + weights[i], 0) === degree));
  const seen = new Uint8Array(n);
  let size = 0, width = 0;
  const best = [Infinity, Infinity, Infinity];
  for (let k = 1; k < (1 << (n - 1)); k++) {
    const v = Math.log2(k & -k);
    const bit = 1 - seen[v];
    seen[v] = bit;
    size += bit ? 1 : -1;
    for (const [u, i] of incident[v]) width += (seen[u] === bit ? -1 : 1) * weights[i];
    if (size % 2) {
      best[0] = Math.min(best[0], width);
      if (size > 1 && size < n - 1) best[1] = Math.min(best[1], width);
    } else if (size >= 4 && size <= n - 4) {
      best[2] = Math.min(best[2], width);
    }
  }
  return best;
}

assert(incident.every(row => row.length >= 3));
const doubled = x.map(value => 2 * value);
assert.deepEqual(rowCounts(coloring), x);
const uses = rowCounts(rows);
assert(w.every(value => value >= 0));
assert.deepEqual(w.map((weight, i) => weight + uses[i]), doubled);
assert.deepEqual(cutMinima(x, 4), [4, 6, 6]);
assert.equal(29 - n + 1, 12);

const extraction = rowCounts(rows.slice(0, 2));
const y = doubled.map((weight, i) => weight - extraction[i]);
assert(y.every(weight => weight >= 0));
assert.equal(cutMinima(y, 6)[0], 6);
assert.equal(cutMinima(w, 3)[0], 3);

const insideA = v => v < 9;
const oldShores = [v => v < 11, v => v < 9 || (11 <= v && v < 13)];
const cuts = oldShores.map(S => edges.flatMap(([u, v], i) => S(u) !== S(v) ? [i] : []));
assert.deepEqual(cuts[0].filter(e => cuts[1].includes(e)), [27, 28]);
assert(w[27] === 0 && w[28] === 0);
assert(y[27] === 0 && y[28] === 2);
for (const [i, cut] of cuts.entries()) {
  assert.equal(cut.reduce((sum, e) => sum + x[e], 0), 6);
  assert.equal(cut.reduce((sum, e) => sum + w[e], 0), 3);
  assert.equal(cut.reduce((sum, e) => sum + y[e], 0), 6);
  assert.equal(new Set(cut.flatMap(e => edges[e])).size, i === 0 ? 12 : 11);
  for (const [j, row] of rows.entries()) {
    assert.equal(cut.filter(e => row.includes(e)).length, i === j ? 5 : 1);
  }
}

const edgeKey = (u, v) => u < v ? u + "," + v : v + "," + u;
const petersen = [[0,7],[0,8],[0,9],[1,5],[1,6],[1,9],[2,4],[2,6],[2,8],[3,4],[3,5],[3,7],[4,9],[5,8],[6,7]];
const relabel = p => p === 0 ? 9 : p - 1;
const petersenEdges = petersen.map(([u, v]) => edgeKey(relabel(u), relabel(v))).sort();
function oddCap(weights) {
  const cap = new Map();
  for (const [i, [u, v]] of edges.entries()) {
    if (!weights[i] || (!insideA(u) && !insideA(v))) continue;
    const key = edgeKey(insideA(u) ? u : 9, insideA(v) ? v : 9);
    cap.set(key, (cap.get(key) ?? 0) + weights[i]);
  }
  return cap;
}
const badCap = oddCap(y);
assert.deepEqual([...badCap.keys()].sort(), petersenEdges);
const cubicCap = oddCap(w);
assert.deepEqual([...cubicCap.keys()].sort(), petersenEdges);
assert([...cubicCap.values()].every(amount => amount === 1));
const cycle = [0, 7, 3, 4, 2, 8];
assert.deepEqual([...badCap].filter(([, amount]) => amount % 2).map(([e]) => e).sort(),
  cycle.map((v, i) => edgeKey(relabel(v), relabel(cycle[(i + 1) % 6]))).sort());

// Check the other cubic contraction: a K4 with three odd stretches.
const chains = [[9,10],[9,16,14,17],[10,15,13,17],[9,18],[10,18],[17,12,11,18]];
const outside = new Map();
for (const [i, [u, v]] of edges.entries()) {
  if (!w[i] || (insideA(u) && insideA(v))) continue;
  const key = edgeKey(insideA(u) ? 18 : u, insideA(v) ? 18 : v);
  assert(!outside.has(key));
  outside.set(key, w[i]);
}
for (const path of chains) for (let j = 1; j < path.length; j++) {
  const key = edgeKey(path[j - 1], path[j]);
  assert.equal(outside.get(key), j % 2 ? 1 : 2);
  outside.delete(key);
}
assert.equal(outside.size, 0);

const difference = edges.flatMap((_, e) => rows[0].includes(e) !== rows[1].includes(e) ? [e] : []);
const vertices = new Set(edges[difference[0]]);
for (const v of vertices) for (const e of difference) if (edges[e].includes(v)) edges[e].forEach(u => vertices.add(u));
assert.equal(vertices.size, 14);
assert.equal(difference.length, 14);
assert([...vertices].every(v => difference.filter(e => edges[e].includes(v)).length === 2));
for (const center of rows.slice(0, 2)) {
  const fixed = rowCounts([center, center]);
  assert.deepEqual(cuts.map(c => c.reduce((sum, e) => sum + doubled[e] - fixed[e], 0)).sort((a, b) => a-b), [2, 10]);
}

const arrangements = [
  [[0,1,2],[0,3],[0,4],[1,3],[1,4],[2,3],[2,4]],
  [[0,1,2],[0,3,4],[1,3],[1,4],[2,3],[2,4],[0]],
];
function countAssignments(labels) {
  const counts = Array.from({ length: 5 }, () => Array(5).fill(0));
  function search(position) {
    if (position === labels.length) return Number(counts.every((row, i) => row[i] >= 2));
    const members = labels[position];
    let sum = 0;
    for (let a = 0; a < 5; a++) for (let b = a + 1; b < 5; b++) {
      if ([a,b].some(i => members.some(j => i !== j && counts[i][j]))) continue;
      for (const i of [a,b]) for (const j of members) counts[i][j]++;
      sum += search(position + 1);
      for (const i of [a,b]) for (const j of members) counts[i][j]--;
    }
    return sum;
  }
  return search(0);
}
assert.deepEqual(arrangements.map(countAssignments), [12,16]);
console.log("18-vertex strict D=12 fixture, Petersen corner, single active 14-cycle, and 12/16 edge assignments verified.");
