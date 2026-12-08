import assert from "node:assert/strict";

// Vertex ranges 0..8, 9..12, 13..16, 17..21 are the four corners.
const edges = [[0,4],[0,5],[0,8],[1,3],[1,5],[1,7],[2,3],[2,4],[2,6],[3,8],[4,7],[5,6],[9,10],[9,11],[9,12],[10,12],[11,12],[13,14],[13,15],[13,16],[14,16],[15,16],[17,19],[17,21],[18,19],[18,20],[18,21],[19,20],[20,21],[4,9],[6,10],[8,11],[8,13],[7,14],[6,15],[10,17],[11,18],[12,19],[14,17],[15,20],[16,21]];
const doubledTypes = new Set([1,5,6]);
const x = edges.map((_, i) => doubledTypes.has(i) ? 2 : 1);
const centers = [[1,3,8,21,28,29,32,33,35,36,37],[1,5,6,18,25,29,30,31,37,38,40]];
const otherRows = [[1,5,7,9,30,14,36,17,21,22,28],[2,4,6,10,34,12,16,17,40,22,25],[0,5,6,11,32,12,16,20,39,23,24]];
const oneCover = [[1,3,8,10,31,12,37,17,21,23,25],[0,4,6,30,33,32,14,36,39,40,22],[1,5,7,9,34,13,15,19,38,24,28],[2,5,6,29,11,35,16,18,20,26,27]];
const w = [1,1,1,1,1,1,1,1,1,1,1,1,0,2,1,2,0,0,1,2,1,0,0,1,1,0,2,2,0,0,0,1,0,1,1,1,0,0,1,1,0];
const coherentRepair = [[1,5,6,21,28,29,30,32,36,37,38],[0,5,6,11,31,14,35,18,20,26,27],[1,3,8,10,31,14,35,18,20,26,27],[0,4,8,9,33,12,16,19,39,23,24],[1,5,7,9,34,13,15,17,40,22,25],[2,3,7,11,33,12,16,19,39,23,24],[2,4,6,10,34,13,15,17,40,22,25],[1,5,6,21,28,29,30,32,36,37,38]];

const n = 22;
const incident = Array.from({ length: n }, () => []);
for (const [i, [u, v]] of edges.entries()) {
  incident[u].push([v, i]);
  incident[v].push([u, i]);
}

function verifyRows(rows) {
  const counts = edges.map(() => 0);
  for (const row of rows) {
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

function minimumOddCut(weights, regularDegree, strictMin = regularDegree) {
  assert(incident.every(row => row.reduce((sum, [, i]) => sum + weights[i], 0) === regularDegree));
  const seen = new Uint8Array(n);
  let cardinality = 0;
  let width = 0;
  let best = Infinity, bestNontrivial = Infinity;
  // Fix the last vertex outside and enumerate all other subsets in Gray order.
  for (let k = 1; k < 1 << (n - 1); k++) {
    const v = Math.log2(k & -k);
    const bit = 1 - seen[v];
    seen[v] = bit;
    cardinality += bit ? 1 : -1;
    for (const [u, i] of incident[v]) width += (seen[u] === bit ? -1 : 1) * weights[i];
    if (cardinality % 2 === 0) continue;
    best = Math.min(best, width);
    if (cardinality > 1 && cardinality < n - 1) bestNontrivial = Math.min(bestNontrivial, width);
  }
  assert.equal(best, regularDegree);
  assert.equal(bestNontrivial, strictMin);
}

const doubled = x.map(amount => 2 * amount);
const firstTwo = verifyRows(centers);
const nextThree = verifyRows(otherRows);
const y = doubled.map((amount, i) => amount - firstTwo[i]);
assert.deepEqual(w.map((amount, i) => amount + firstTwo[i] + nextThree[i]), doubled);
assert(w.every(amount => amount >= 0));
assert.deepEqual(verifyRows(oneCover), x);
assert(y.every(amount => amount >= 0));
minimumOddCut(x, 4, 6);
minimumOddCut(w, 3);
minimumOddCut(y, 6);

const oddCorner = (v) => v < 9;
const cuts = [v => v < 13, v => v < 9 || (13 <= v && v < 17)].map(inShore =>
  edges.flatMap(([u, v], i) => inShore(u) !== inShore(v) ? [i] : []));
for (const [i, cut] of cuts.entries()) {
  assert.equal(cut.length, 6);
  assert(cut.every(edge => x[edge] === 1));
  assert.equal(new Set(cut.flatMap(edge => edges[edge])).size, 12);
  assert.equal(cut.reduce((sum, e) => sum + w[e], 0), 3);
  assert.equal(cut.reduce((sum, e) => sum + y[e], 0), 6);
  for (const [j, row] of [...centers, ...otherRows].entries()) {
    assert.equal(cut.filter(edge => row.includes(edge)).length, i === j ? 5 : 1);
  }
}

// Retain old vertices 0..8, add apex 9 and aggregate all ports by old endpoint.
const combined = new Map();
function edgeKey(u, v) {
  return u < v ? u + "," + v : v + "," + u;
}
for (const [i, [u, v]] of edges.entries()) {
  if (!y[i] || (!oddCorner(u) && !oddCorner(v))) continue;
  const e = edgeKey(oddCorner(u) ? u : 9, oddCorner(v) ? v : 9);
  combined.set(e, (combined.get(e) ?? 0) + y[i]);
}
const liftedLabels = Array.from({ length: 10 }, (_, i) => i === 0 ? 9 : i - 1);
const petersen = [[0,7],[0,8],[0,9],[1,5],[1,6],[1,9],[2,4],[2,6],[2,8],[3,4],[3,5],[3,7],[4,9],[5,8],[6,7]];
assert.deepEqual([...combined.keys()].sort(),
  petersen.map(([u, v]) => edgeKey(liftedLabels[u], liftedLabels[v])).sort());
const oddSupport = [...combined].filter(([, w]) => w % 2).map(([edge]) => edge).sort();
const cycle = [0, 7, 3, 4, 2, 8];
assert.deepEqual(oddSupport, cycle.map((v, i) =>
  edgeKey(liftedLabels[v], liftedLabels[cycle[(i + 1) % 6]])).sort());
assert.equal(edges.filter(([u, v], i) => oddCorner(u) !== oddCorner(v) && !y[i]).length, 1);

const rings = [[3,5,6,33,8,38,30,35],[18,32,21,31,40,36,28,25]];
assert.deepEqual(rings.flat().sort((a, b) => a - b),
  edges.flatMap((_, i) => centers[0].includes(i) !== centers[1].includes(i) ? [i] : []));
const flip = (row, ring) => [...new Set([...row, ...ring])]
  .filter(edge => row.includes(edge) !== ring.includes(edge)).sort((a, b) => a - b);
for (const ring of rings) {
  const vertices = new Set(edges[ring[0]]);
  for (const v of vertices) {
    for (const e of ring) if (edges[e].includes(v)) edges[e].forEach(u => vertices.add(u));
  }
  assert.equal(vertices.size, 8);
  assert([...vertices].every(v => ring.filter(e => edges[e].includes(v)).length === 2));
  for (const [i, row] of centers.entries()) {
    const extraction = verifyRows([flip(row, ring), centers[1 - i]]);
    assert(cuts.some(cut => cut.reduce((sum, e) => sum + doubled[e] - extraction[e], 0) === 4));
  }
}
assert.deepEqual(coherentRepair[0], flip(centers[0], rings[0]));
assert.deepEqual(coherentRepair.at(-1), flip(centers[1], rings[1]));
assert.deepEqual(verifyRows(coherentRepair), doubled);
const repairedExtraction = verifyRows([coherentRepair[0], coherentRepair.at(-1)]);
const repaired = doubled.map((amount, i) => amount - repairedExtraction[i]);
for (const inShore of [oddCorner, v => v >= 17, v => v < 13, v => v < 9 || (13 <= v && v < 17)]) {
  assert.equal(edges.reduce((sum, [u, v], i) => sum + (inShore(u) !== inShore(v) ? repaired[i] : 0), 0), 6);
}
console.log("Verified the strict 22-vertex example, cubic remainder, marked Petersen 6-cycle, and double cover.");
