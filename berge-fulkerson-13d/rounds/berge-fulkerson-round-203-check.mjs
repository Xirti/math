import assert from "node:assert/strict";

const sizes = [12, 6, 6, 6, 2];
const starts = [0, 12, 18, 24, 30];
const ports = [10, 11, 28, 29];
const r = 5;
const blanks = [
  [[0,1],[2,3],[4,5],[6,16],[7,15],[8,13],[9,14],[10,12],[11,17],[22,19],[18,21],[23,20],[27,26],[25,28],[24,29]],
  [[1,2],[3,4],[0,5],[6,16],[7,15],[8,13],[9,14],[10,12],[11,17],[22,19],[18,21],[23,20],[27,26],[25,28],[24,29]],
  [[0,1],[2,3],[4,5],[11,8],[9,6],[10,7],[12,23],[13,22],[14,20],[15,18],[16,19],[17,21],[28,25],[29,24],[26,27]],
  [[1,2],[3,4],[0,5],[11,8],[9,6],[10,7],[12,23],[13,22],[14,20],[15,18],[16,19],[17,21],[28,25],[29,24],[26,27]],
  [[1,2],[3,4],[0,5],[8,6],[7,11],[10,9],[17,12],[14,15],[16,13],[18,27],[19,26],[20,24],[21,29],[22,25],[23,28]],
  [[0,8],[1,6],[2,7],[3,11],[4,10],[5,9],[17,12],[14,15],[16,13],[18,27],[19,26],[20,24],[21,29],[22,25],[23,28]],
  [[0,1],[2,3],[4,5],[8,6],[7,11],[10,9],[16,13],[18,27],[19,26],[20,24],[21,29],[22,25],[23,28],[17,14],[12,15]],
  [[0,8],[1,6],[2,7],[3,11],[4,10],[5,9],[16,13],[18,27],[19,26],[20,24],[21,29],[22,25],[23,28],[17,14],[12,15]],
];
const full = [
  [[0,1],[2,3],[4,5],[6,7],[8,9],[13,16],[17,14],[12,15],[22,18],[23,20],[19,21],[26,25],[27,24]],
  [[1,2],[3,4],[0,5],[6,7],[8,9],[13,16],[17,14],[12,15],[22,18],[23,20],[19,21],[26,25],[27,24]],
];
const onefold = [
  [[0,1],[2,3],[4,5],[6,16],[7,15],[10,12],[11,17],[24,29],[13,22],[14,20],[18,27],[23,28],[8,9],[19,21],[25,26],[30,31]],
  [[0,1],[2,3],[4,5],[8,13],[26,27],[25,28],[6,9],[7,10],[12,23],[16,19],[17,21],[14,15],[20,24],[18,22],[11,30],[29,31]],
  [[9,14],[20,23],[1,2],[3,4],[0,5],[15,18],[6,8],[7,11],[12,17],[13,16],[19,26],[21,29],[22,25],[24,27],[10,30],[28,31]],
  [[19,22],[18,21],[20,23],[26,27],[25,28],[24,29],[1,2],[3,4],[0,5],[8,11],[9,10],[13,16],[14,17],[12,15],[6,7],[30,31]],
  [[13,16],[18,27],[19,26],[20,24],[21,29],[22,25],[23,28],[0,8],[1,6],[2,7],[3,11],[4,10],[5,9],[14,17],[12,15],[30,31]],
];

const key = ([a, b]) => Math.min(a, b) * 32 + Math.max(a, b);
function counts(rows) {
  const result = new Map();
  for (const row of rows) {
    for (const edge of row) {
      const e = key(edge);
      result.set(e, (result.get(e) ?? 0) + 1);
    }
  }
  return result;
}
function checkMatching(row, vertices) {
  assert.deepEqual(row.flat().sort((a, b) => a - b), vertices);
}
const all = Array.from({ length: 32 }, (_, i) => i);
const largeShore = all.slice(0, 30);
blanks.forEach(row => checkMatching(row, largeShore));
full.forEach(row => checkMatching(row, largeShore.filter(a => !ports.includes(a))));
onefold.forEach(row => checkMatching(row, all));
const doubleCounts = counts([...blanks, ...full]);
const graph = new Map([...doubleCounts].map(([e, n]) => {
  assert.equal(n % 2, 0);
  return [e, n / 2];
}));
ports.forEach((a, i) => graph.set(key([a, i < 2 ? 30 : 31]), 1));
graph.set(key([30, 31]), r - 2);
assert.deepEqual(counts(onefold), graph);
assert.equal(graph.size - all.length + 1, 27);

const byBlock = (a) => starts.findLastIndex(s => s <= a);
const internal = sizes.map(() => []);
const seams = sizes.map(() => []);
const stubs = sizes.map(() => []);
const neighbours = all.map(() => []);
for (const [e, weight] of graph) {
  const a = Math.floor(e / 32);
  const b = e % 32;
  neighbours[a].push(b);
  neighbours[b].push(a);
  const g = byBlock(a);
  const h = byBlock(b);
  const local = [a - starts[g], b - starts[h], weight];
  if (g === h) {
    internal[g].push(local);
  } else if (h === 4) {
    stubs[g].push(local);
  } else {
    assert.equal(h, g + 1);
    seams[h].push(local);
  }
}
const colour = new Map([[0, 0]]);
let oddCycle = false;
for (const [a, c] of colour) {
  for (const b of neighbours[a]) {
    if (!colour.has(b)) colour.set(b, 1 - c);
    else if (colour.get(b) === c) oddCycle = true;
  }
}
assert.equal(colour.size, 32);
assert(oddCycle);

const cuts = (edges, a, b) =>
  edges.reduce((sum, [i, j, w]) => sum + (((a >> i) ^ (b >> j)) & 1) * w, 0);
const pops = sizes.map(n => Array.from(
  { length: 1 << n }, (_, mask) => mask.toString(2).replaceAll("0", "").length,
));
const minCuts = Array(33).fill(Infinity);
for (let small = 0; small < 4; small++) {
  const localCuts = (g, m) => cuts(internal[g], m, m) + cuts(stubs[g], m, small);
  let dp = pops[0].map((n, m) =>
    minCuts.map((_, k) => k === n ? localCuts(0, m) : Infinity));
  for (let g = 1; g < 4; g++) {
    const next = pops[g].map(() => Array(33).fill(Infinity));
    for (let m = 0; m < next.length; m++) {
      const own = pops[g][m];
      const local = localCuts(g, m);
      for (let prev = 0; prev < dp.length; prev++) {
        const extra = local + cuts(seams[g], prev, m);
        for (let k = 0; k <= 30 - own; k++) {
          next[m][k + own] = Math.min(next[m][k + own], dp[prev][k] + extra);
        }
      }
    }
    dp = next;
  }
  for (const row of dp) {
    row.forEach((cost, k) => {
      const size = k + pops[4][small];
      if (size <= 32) {
        minCuts[size] = Math.min(minCuts[size], cost + cuts(internal[4], small, small));
      }
    });
  }
}
assert.deepEqual(minCuts, [0,5,4,7,8,9,6,9,8,9,10,9,8,9,8,9,8,9,8,9,8,9,10,9,8,9,6,9,8,7,4,5,0]);
assert(minCuts.every((cost, k) => k <= 1 || k >= 31 ||
  cost >= (k % 2 ? 7 : k === 2 || k === 30 ? 4 : 6)));

const groupMasks = [3, 12, 240];
const select = (mask) => blanks.filter((_, i) => (mask >> i) & 1);
const parity = (rows) => [...counts(rows)].filter(([, n]) => n % 2)
  .map(([e]) => e).sort((a, b) => a - b);
const cycle = [[0, 1], [1, 2], [2, 3], [3, 4], [4, 5], [5, 0]];
for (const mask of groupMasks) assert.deepEqual(parity(select(mask)), parity([cycle]));
const dependencies = [];
for (let mask = 1; mask < 256; mask++) {
  if (parity(select(mask)).length) continue;
  const remaining = counts([...full, ...select(255 ^ mask)]);
  for (const [g, group] of groupMasks.entries()) {
    const [a, b] = [starts[g], starts[g + 1]];
    const interval = [...graph].filter(([e]) =>
      Math.floor(e / 32) >= a && Math.floor(e / 32) < b && e % 32 >= b && e % 32 < starts[g + 2]);
    assert.equal(interval.reduce((s, [, w]) => s + w, 0), [6, 6, 12][g]);
    for (const [e, w] of interval) {
      assert.equal(remaining.get(e) ?? 0, (mask & group) === group ? 0 : 2 * w);
    }
  }
  dependencies.push(mask);
}
assert.deepEqual(dependencies, [15, 243, 252]);
assert(dependencies.every((a, i) => dependencies.slice(i + 1).every(b => a & b)));

// Toggle the same 6-cycle between one full row and one row from each group.
const cycleKeys = new Set(cycle.map(key));
function switchCycle(a, b) {
  const aa = a.filter(edge => cycleKeys.has(key(edge)));
  const bb = b.filter(edge => cycleKeys.has(key(edge)));
  assert.deepEqual([...new Set([...aa, ...bb].map(key))].sort((x, y) => x - y), parity([cycle]));
  return [
    [...a.filter(edge => !cycleKeys.has(key(edge))), ...bb],
    [...b.filter(edge => !cycleKeys.has(key(edge))), ...aa],
  ];
}
const moved = blanks.slice();
let movingFull = full[0];
for (const i of [1, 2, 4]) {
  [movingFull, moved[i]] = switchCycle(movingFull, moved[i]);
  checkMatching(movingFull, largeShore.filter(a => !ports.includes(a)));
  checkMatching(moved[i], largeShore);
}
assert.deepEqual(counts([movingFull, full[1], ...moved]), doubleCounts);
for (const mask of groupMasks) {
  assert.deepEqual(parity(moved.filter((_, i) => (mask >> i) & 1)), []);
}

console.log({ minCuts, dependencies, afterDisjoint: groupMasks, onefoldVerified: true });
