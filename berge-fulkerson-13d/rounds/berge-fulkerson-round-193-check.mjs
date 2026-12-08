import assert from "node:assert/strict";

const n = 18;
const edges = [[0,4],[0,5],[0,8],[1,3],[1,5],[1,7],[2,3],[2,4],[2,6],[3,8],[4,7],[5,6],[9,11],[9,13],[10,13],[11,12],[12,13],[14,15],[16,17],[6,14],[10,14],[8,15],[11,15],[7,16],[11,17],[8,17],[12,16],[4,9],[6,10],[9,10]];
const W = [1,1,1,1,1,1,1,1,1,1,1,1,0,1,0,1,2,1,2,1,1,1,1,1,1,0,0,0,0,2];
const original = [[1,3,8,16,20,22,23,25,27],[1,5,6,14,19,21,24,26,27],[1,5,7,9,12,16,17,18,28],[2,4,6,10,13,15,17,18,28],[0,5,6,11,12,14,17,25,26]];
const edgeE = 27;
const edgeF = 28;
const E = [1,5,8,9,27,14,15,17,18];
const Q = [0,4,8,9,23,29,24,16,17];
const S = [0,5,6,11,21,12,20,16,18];
const L = [1,3,8,10,25,12,14,26,17];
const U = [0,4,6,19,23,25,29,22,16];
const extracted = [[1,5,7,9,28,13,24,26,17],[2,4,6,27,28,23,24,16,17]];
const replacementReserve = [[0,5,6,11,21,13,20,15,18],[1,3,7,19,23,25,29,22,16],[2,4,6,10,19,29,22,16,18]];
const oneCover = [[0,4,6,19,23,21,29,24,16],[1,3,8,10,25,12,14,26,17],[1,5,7,9,28,13,15,17,18],[2,5,6,27,11,20,22,16,18]];

const full = (1 << n) - 1;
const adjacency = Array.from({length: n}, () => []);
for (const [id, [a,b]] of edges.entries()) {
  adjacency[a].push([b,id]);
  adjacency[b].push([a,id]);
}
const maskOf = vertices => vertices.reduce((mask, v) => mask | (1 << v), 0);
const popcount = mask => mask.toString(2).replaceAll("0", "").length;
const cut = mask => edges.flatMap(([a,b], i) => (mask >> a & 1) !== (mask >> b & 1) ? [i] : []);
const cuts = [
  cut(maskOf([0,1,2,3,4,5,6,7,8,14,15])),
  cut(maskOf([0,1,2,3,4,5,6,7,8,16,17])),
];
const crossing = (C, row) => C.filter(e => row.includes(e)).length;
const single = row => cuts.every(C => crossing(C,row) === 1);
const counts = rows => edges.map((_, e) => rows.filter(R => R.includes(e)).length);
const add = (a,b) => a.map((v,e) => v + b[e]);
const minus = (a,b) => a.map((v,e) => v - b[e]);
const fits = (w,row) => row.every(e => w[e] > 0);
const perfect = row => row.length === n / 2 && new Set(row.flatMap(e => edges[e])).size === n;
const degrees = weights => adjacency.map(ns => ns.reduce((sum, [,e]) => sum + weights[e], 0));

const T = counts(original);
const double = add(W,T);
const x = double.map(v => v / 2);
assert.equal(new Set(edges.map(uv => uv.join(","))).size, edges.length);
assert.ok(edges.every(([a,b]) => a !== b));
assert.ok(x.every(v => Number.isInteger(v) && v > 0));
assert.ok(adjacency.every(ns => ns.length >= 3));
assert.deepEqual(degrees(x), Array(n).fill(4));
assert.deepEqual(degrees(W), Array(n).fill(3));
assert.ok(original.every(perfect));
assert.deepEqual(cuts[0].filter(e => cuts[1].includes(e)), [edgeE,edgeF]);
assert.ok(cuts.every(C => C.length === 6 && C.every(e => x[e] === 1)));
assert.deepEqual(cuts.map(C => original.map(R => crossing(C,R))), [[5,1,1,1,1],[1,5,1,1,1]]);
assert.equal(W[edgeE] + W[edgeF], 0);
assert.ok([0,1,7,8,11].every(e => W[e] > 0));
const reached = new Set([0]);
for (const a of reached) for (const [b,e] of adjacency[a]) if (W[e] > 0) reached.add(b);
assert.equal(reached.size, n);

let minOddW = Infinity;
let minNontrivialX = Infinity;
const privateCuts = [0,0,0,0,0];
// The fixed last vertex selects one representative per cut.
for (let mask = 1; mask < (1 << (n - 1)); mask++) {
  const size = popcount(mask);
  if (size % 2 === 0) continue;
  const C = cut(mask);
  const xCut = C.reduce((sum,e) => sum + x[e], 0);
  minOddW = Math.min(minOddW, C.reduce((sum,e) => sum + W[e], 0));
  if (size > 1 && size < n - 1) minNontrivialX = Math.min(minNontrivialX, xCut);
  if (C.length === 6 && xCut === 6) {
    const profile = original.map(R => crossing(C,R));
    for (const j of privateCuts.keys()) {
      if (profile.every((c,i) => c === (i === j ? 5 : 1))) privateCuts[j]++;
    }
  }
}
assert.equal(minOddW, 3);
assert.equal(minNontrivialX, 6);
assert.deepEqual(privateCuts, [1,1,0,0,0]);

function matchings(vertices, weights) {
  const result = [];
  function visit(mask, row) {
    if (!mask) {
      result.push(row);
      return;
    }
    const a = 31 - Math.clz32(mask & -mask);
    for (const [b,e] of adjacency[a]) if ((mask >> b & 1) && weights[e] > 0) {
      visit(mask ^ (1 << a) ^ (1 << b), [...row,e]);
    }
  }
  visit(vertices, []);
  return result;
}
const A = (1 << 9) - 1;
const cap = new Map([4,6,7,8].map(v => [v, matchings(A ^ (1 << v),T)]));
assert.deepEqual([...cap.values()], [
  [[1,5,8,9],[2,5,6,11]], [[1,5,7,9],[2,4,6,10]],
  [[0,4,8,9],[2,3,7,11]], [[0,5,6,11],[1,3,8,10]],
]);
const pairTable = cap.get(4).map(R => {
  const partners = [];
  for (const [p, ms] of cap) for (const [q, ns] of cap) if (p <= q) {
    for (const M of ms) for (const N of ns) {
      if (counts([R,M,N]).every((v,e) => v <= T[e])) partners.push([p,q,M,N]);
    }
  }
  return partners;
});
assert.deepEqual(pairTable, [
  [[6,8,[2,4,6,10],[0,5,6,11]]], [[6,8,[1,5,7,9],[1,3,8,10]]],
]);

const singles = matchings(full,T).filter(single);
const fixedE = singles.filter(R => R.includes(edgeE));
const triangle = maskOf([6,10,14]);
const surviving = [];
for (const R of fixedE) {
  const afterR = minus(T,counts([R]));
  let feasiblePairs = 0;
  for (const [i,M] of singles.entries()) if (fits(afterR,M)) {
    const afterM = minus(afterR,counts([M]));
    for (const N of singles.slice(i)) if (fits(afterM,N)) {
      const remaining = minus(afterM,counts([N]));
      assert.ok(cut(triangle).every(e => remaining[e] === 0));
      assert.ok([19,20,edgeF].every(e => remaining[e] === 1));
      feasiblePairs++;
    }
  }
  surviving.push(feasiblePairs);
}
assert.equal(singles.length, 12);
assert.deepEqual(surviving, [1,1]);

assert.ok([Q,E,S,L,U,...extracted,...replacementReserve,...oneCover].every(perfect));
assert.ok(fits(W,Q));
assert.ok([E,S,L].every(single) && E.includes(edgeE));
assert.deepEqual(counts([E,S,L,U,...extracted]), add(T,counts([Q])));
assert.deepEqual(counts(replacementReserve), add(minus(W,counts([Q])),counts([U])));
assert.deepEqual(counts([E,S,L,...extracted,...replacementReserve]), double);
assert.deepEqual(counts(oneCover), x);

function isEvenFactor(weights) {
  const unseen = new Set(adjacency.keys());
  for (const root of unseen) {
    const component = new Set([root]);
    for (const a of component) for (const [b,e] of adjacency[a]) {
      if (weights[e] > 0) component.add(b);
    }
    if (component.size % 2 !== 0) return false;
    for (const a of component) unseen.delete(a);
  }
  return true;
}
const allSingles = matchings(full,x).filter(single);
const reserveRows = matchings(full,W);
assert.equal(reserveRows.length, 8);
const quartets = [];
for (const reserveRow of reserveRows) {
  const enlarged = add(T,counts([reserveRow]));
  let feasible = 0;
  let evenComplement = 0;
  for (const first of allSingles.filter(row => row.includes(edgeE))) {
    if (!fits(enlarged,first)) continue;
    function choose(cap, start, remaining) {
      if (remaining === 0) {
        feasible++;
        if (isEvenFactor(cap)) evenComplement++;
        return;
      }
      for (let i = start; i < allSingles.length; i++) {
        const row = allSingles[i];
        if (fits(cap,row)) choose(minus(cap,counts([row])),i,remaining-1);
      }
    }
    choose(minus(enlarged,counts([first])),0,3);
  }
  quartets.push([feasible,evenComplement]);
}
assert.deepEqual(quartets, [[0,0],[2,0],[6,0],[0,0],[6,0],[3,0],[2,0],[3,0]]);
assert.deepEqual(cuts.map(C => crossing(C,U)),[3,1]);
console.log(JSON.stringify({minOddW,minNontrivialX,privateCuts,coneDimension:edges.length-n+1,
  simultaneousSingles:singles.length,feasiblePairsPerESingle:surviving,oneCover:true,
  exactBorrowingDoubleCover:true,quartets}));
