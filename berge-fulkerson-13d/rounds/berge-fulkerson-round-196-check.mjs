import assert from "node:assert/strict";

const edges = [[0,5],[0,13],[1,0],[2,17],[2,15],[3,8],[4,1],[4,15],[5,8],[6,5],[6,19],[7,18],[1,16],[8,14],[9,2],[10,4],[10,9],[11,7],[12,18],[12,19],[13,7],[11,6],[14,15],[14,12],[3,19],[16,3],[17,18],[10,11],[17,13],[9,16]];
const doubleEdges = [3,0,12,24,7,21,20,13,16,18];
const u = 2;
const v = 17;
const n = 20;
const seed = [25854233,26345753,3417698,2157730,5050948,4282500];
const blank = 2534433;
const retiring = [25854233,3417698,4282500];
const replacement = [857609,5267794,27429028];
const oneFold = [26345753,2157730,5050948];

function incidence(pairs, order) {
  const adj = Array.from({length:order}, () => []);
  for (const [e,[a,b]] of pairs.entries()) {
    adj[a].push([b,e]);
    adj[b].push([a,e]);
  }
  return adj;
}
const mainAdj = incidence(edges,n);
assert.ok(mainAdj.every(neighbours => neighbours.length === 3));
assert.equal(new Set(edges.map(([a,b]) => [Math.min(a,b),Math.max(a,b)].join())).size,30);
const oldCycle = [1,4,10,9,16];
assert.ok(oldCycle.every((a,i) => mainAdj[a].some(([b]) => b === oldCycle[(i+1)%5])));
const visited = new Set([0]);
for (const a of visited) for (const [b] of mainAdj[a]) visited.add(b);
assert.equal(visited.size,n);
assert.equal(new Set(doubleEdges.flatMap(i => edges[i])).size,n);
assert.equal(doubleEdges.length,n/2);
assert.deepEqual(edges[3],[u,v]);
assert.ok(doubleEdges.includes(3));

let shore = 0, size = 0, cutH = 0, cut4 = 0;
let oddH = Infinity, even4 = Infinity;
for (let index = 1; index < 1 << (n-1); index++) {
  const a = 31 - Math.clz32(index & -index);
  const had = shore >> a & 1;
  for (const [b,e] of mainAdj[a]) {
    const delta = (shore >> b & 1) === had ? 1 : -1;
    cutH += delta;
    cut4 += delta * (1 + Number(doubleEdges.includes(e)));
  }
  shore ^= 1 << a;
  size += had ? -1 : 1;
  if (size % 2 && size > 1 && size < n-1) oddH = Math.min(oddH,cutH);
  if (size % 2 === 0 && size >= 4 && size <= n-4) even4 = Math.min(even4,cut4);
}
assert.equal(oddH,5);
assert.equal(even4,6);

const A = Array.from({length:n}, (_,i) => i).filter(i => i !== u && i !== v);
const localOriginalIds = edges.flatMap(([a,b],e) => A.includes(a) && A.includes(b) ? [e] : []);
const local = localOriginalIds.map(e => edges[e].map(x => A.indexOf(x)));
const terminals = [u,v].flatMap(a => mainAdj[a].flatMap(([b]) => A.includes(b) ? [A.indexOf(b)] : []));
assert.deepEqual(terminals,[14,8,16,12]);
const adj = incidence(local,A.length);

function flags(row) {
  let used = 0;
  for (const [e,[a,b]] of local.entries()) if (row >> e & 1) {
    for (const vertex of [a,b]) {
      assert.equal(used >> vertex & 1,0);
      used |= 1 << vertex;
    }
  }
  const missing = ((1<<A.length)-1) ^ used;
  let state = 0, actual = 0;
  for (const [i,a] of terminals.entries()) if (missing >> a & 1) {
    state |= 1 << i;
    actual |= 1 << a;
  }
  assert.equal(actual,missing);
  return state;
}
const rowCounts = rows => local.map((_,e) => rows.reduce((sum,row) => sum + (row>>e&1),0));
const caps = (r,multiple) => localOriginalIds.map(e =>
  multiple * (1 + (r-3)*Number(doubleEdges.includes(e))),
);
assert.deepEqual(rowCounts(seed),caps(3,2));
assert.deepEqual(rowCounts([blank]),caps(4,1).map((v,e) => v-caps(3,1)[e]));
assert.equal(flags(blank),0);
assert.deepEqual(seed.map(flags).sort((a,b) => a-b),[0,0,0,5,10,15]);
assert.deepEqual(rowCounts(oneFold),caps(3,1));
assert.deepEqual(oneFold.map(flags).sort((a,b)=>a-b),[0,5,10]);

const key = rows => rows.slice().sort((a,b) => a-b).join(",");
const initial = [...seed,blank,blank];
const states = new Map([[key(initial),initial]]);
const compatible = rows => rows.every(m => ![3,12,15].includes(flags(m)));
for (const rows of states.values()) {
  assert.ok(!compatible(rows));
  assert.ok(rows.includes(blank));
  for (let i=0; i<rows.length; i++) for (let j=i+1; j<rows.length; j++) {
    const differences = rows[i] ^ rows[j];
    let unused = differences;
    while (unused) {
      const e = 31 - Math.clz32(unused & -unused);
      const reached = new Set(local[e]);
      let component = 0;
      for (const a of reached) for (const [b,k] of adj[a]) {
        if (differences >> k & 1) {
          reached.add(b);
          component |= 1 << k;
        }
      }
      unused ^= component;
      const changed = rows.slice();
      changed[i] ^= component;
      changed[j] ^= component;
      assert.deepEqual(rowCounts(changed),caps(4,2));
      if (!states.has(key(changed))) states.set(key(changed),changed);
    }
  }
}
assert.equal(states.size,18);

assert.deepEqual(rowCounts(retiring),rowCounts(replacement));
const traded = initial.slice();
for (const row of retiring) {
  const index = traded.indexOf(row);
  assert.ok(index >= 0);
  traded.splice(index,1);
}
traded.push(...replacement);
assert.ok(compatible(traded));
assert.deepEqual(rowCounts(traded),caps(4,2));
assert.deepEqual(traded.map(flags).sort((a,b)=>a-b),[0,0,0,0,5,5,10,10]);
console.log(JSON.stringify({oddH,even4,reachable:states.size,
  minBlank:Math.min(...[...states.values()].map(rows=>rows.filter(m=>m===blank).length)),
  compatibleAfterThreeRowTrade:true}));
