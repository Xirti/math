import assert from "node:assert/strict";

const edges = [[0,7],[0,8],[0,9],[1,5],[1,6],[1,9],[2,4],[2,6],[2,8],[3,4],[3,5],[3,7],[4,9],[5,8],[6,7]];
const seam = 0;
const A = [1,2,3,4,5,6,8,9];
const ports = [8,9,3,6];
const F = [3,6];
const B = [4,8,10,12];
const C = [5,7,9,13];
const pole = edges.flatMap(([u,v], e) => A.includes(u) && A.includes(v) ? [e] : []);
const counts = rows => edges.map((_, e) => rows.filter(row => row.includes(e)).length);
const vertices = row => row.flatMap(e => edges[e]);
const holes = row => ports.reduce((mask,v,i) => mask | (vertices(row).includes(v) ? 0 : 1<<i),0);
const allowed = f => [0,5,6,9,10].includes(f);
const cross = f => [5,6,9,10].includes(f);

function enumerate(remaining, available, row, matchings) {
  if (remaining.length === 0) {
    matchings.push(row);
    return;
  }
  const [a,...rest] = remaining;
  for (const e of available) {
    const [p,q] = edges[e];
    if (a !== p && a !== q) continue;
    const b = a === p ? q : p;
    if (rest.includes(b)) enumerate(rest.filter(v => v !== b), available, [...row,e], matchings);
  }
}
const perfect = [];
enumerate(Array.from({length:10},(_,i) => i), [...edges.keys()], [], perfect);
assert.equal(perfect.length,6);
assert.ok(counts(perfect).every(d => d === 2));
assert.deepEqual(perfect.filter(row => row.includes(seam)).map(row => row.filter(e => e !== seam)),[B,C]);

const complements = perfect.map(row => {
  const remainingEdges = edges.filter((_,e) => !row.includes(e));
  const unseen = new Set(edges.flat());
  const sizes = [];
  for (const u of unseen) {
    const component = new Set([u]);
    for (const v of component) for (const [a,b] of remainingEdges) {
      if (v === a) component.add(b);
      if (v === b) component.add(a);
    }
    sizes.push(component.size);
    for (const v of component) unseen.delete(v);
  }
  return sizes;
});
assert.ok(complements.every(c => c.length === 2 && c.every(n => n === 5)));

const local = [];
for (let f=0; f<16; f++) {
  if (f.toString(2).replaceAll("0","").length%2 !== 0) continue;
  const removed = new Set(ports.filter((_,i) => (f>>i&1)!==0));
  enumerate(A.filter(v => !removed.has(v)),pole,[],local);
}
assert.deepEqual([F,B,C].map(holes),[15,0,0]);
assert.deepEqual(counts([F,B,C]),edges.map((_,e) => +pole.includes(e)));

function capacityKey(rows) {
  return counts(rows).join(",");
}
function groupByCapacity(rows, k) {
  const table = new Map();
  function visit(subset, lower) {
    if (subset.length === k) {
      const key = capacityKey(subset);
      table.set(key,(table.get(key) ?? false) || subset.some(row => cross(holes(row))));
      return;
    }
    for (let i=lower; i<rows.length; i++) visit([...subset,rows[i]],i);
  }
  visit([],0);
  return table;
}
const start = [F,F,B,B,B,C,C];
const verified = [null,new Set(),new Set(),new Set()];
for (const k of [1,2,3]) {
  const alternatives = groupByCapacity(local,k);
  function test(subset, lower) {
    if (subset.length === k) {
      const key = capacityKey(subset);
      assert.equal(alternatives.get(key),false);
      verified[k].add(key);
      return;
    }
    for (let i=lower; i<start.length; i++) test([...subset,start[i]],i+1);
  }
  test([],0);
}
const four = perfect.filter(row => !row.includes(seam)).map(row => row.filter(e => pole.includes(e)));
assert.equal(four.length,4);
assert.deepEqual(counts(four),counts([F,F,B,C]));
assert.ok(four.every(row => cross(holes(row)) && allowed(holes(row))));

let minOdd = Infinity, minLargeEven = Infinity;
for (let sides=1; sides<512; sides++) {
  const cardinality = sides.toString(2).replaceAll("0","").length;
  const cut = edges.filter(([u,v]) => (sides>>u&1)!==(sides>>v&1)).length;
  if (cardinality%2 && cardinality > 1 && cardinality < 9) minOdd = Math.min(minOdd,cut);
  if (cardinality%2 === 0 && cardinality >=4 && cardinality <=6) minLargeEven = Math.min(minLargeEven,cut);
}
assert.equal(minOdd,5);
assert.equal(minLargeEven,6);
console.log(JSON.stringify({perfect:perfect.length,nontrivialOdd:minOdd,largeEven:minLargeEven,
  poolsWithoutCrossPair:verified.slice(1).map(s=>s.size),fourRowTrade:four}));
