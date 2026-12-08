import assert from "node:assert/strict";

const petersen = [[0,7],[0,8],[0,9],[1,5],[1,6],[1,9],[2,4],[2,6],[2,8],[3,4],[3,5],[3,7],[4,9],[5,8],[6,7]];
const pClosureRows = [[[1,5],[2,6],[3,4],[8,9]],[[1,6],[2,8],[3,5],[4,9]],[[1,9],[2,4],[3,6],[5,8]]];
const count = edges => {
  const weights = new Map();
  for (const edge of edges) {
    const k = edge.slice().sort((a,b) => a-b).join(",");
    weights.set(k,(weights.get(k) ?? 0) + 1);
  }
  return [...weights].sort(([a],[b]) => a.localeCompare(b));
};
const vertices = n => Array.from({length:n},(_,i) => i);
const isMatching = (edges, n) => edges.length * 2 === n && new Set(edges.flat()).size === n;
const on = (mask,v) => Boolean((mask >> v) & 1);
const cut = (edges,mask) => edges.filter(([a,b]) => on(mask,a) !== on(mask,b)).length;
const pop = mask => mask.toString(2).replaceAll("0","").length;

function minCuts(edges,n) {
  let strictlyOdd = Infinity;
  let largeEven = Infinity;
  for (let mask=1; mask<(1<<(n-1)); mask++) {
    const size = pop(mask);
    if (size%2 && size>1 && size<n-1) strictlyOdd = Math.min(strictlyOdd,cut(edges,mask));
    if (size%2===0 && size>=4 && size<=n-4) largeEven = Math.min(largeEven,cut(edges,mask));
  }
  return [strictlyOdd,largeEven];
}

const perfect = [];
function enumeratePetersen(remaining,matched) {
  if (!remaining.length) {
    perfect.push(matched);
    return;
  }
  const [a,...rest] = remaining;
  for (const [i,edge] of petersen.entries()) {
    if (!edge.includes(a)) continue;
    const b = edge.find(v => v!==a);
    if (rest.includes(b)) enumeratePetersen(rest.filter(v => v!==b),[...matched,i]);
  }
}
enumeratePetersen(vertices(10),[]);
assert.equal(perfect.length,6);
assert.deepEqual(count(perfect.flatMap(row => row.map(i => petersen[i]))),
  count(petersen.concat(petersen)));
for (const [i,M] of perfect.entries()) for (const N of perfect.slice(i+1)) {
  assert.equal(M.filter(e => N.includes(e)).length,1);
}
const pSeam = [[8,9],[3,6]];
const pInterior = petersen.filter(edge => !edge.includes(0) && !edge.includes(7));
assert.ok(pClosureRows.every(row => isMatching(row,8) && row.flat().every(v => v!==0 && v!==7)));
assert.deepEqual(count(pClosureRows.flat()),count(pInterior.concat(pSeam)));
assert.deepEqual(pClosureRows.map(row => row.filter(e => pSeam.some(f => f.join()===e.join())).length),[1,0,1]);
const distinguished = pClosureRows[1].concat([[0,7]]);
assert.ok(perfect.some(row => JSON.stringify(count(row.map(i => petersen[i])))===JSON.stringify(count(distinguished))));
assert.deepEqual(minCuts(petersen,10),[5,6]);

const A = [[0,1],[2,3],[4,5],[6,7],[8,10],[9,11]];
const B = [[8,9],[10,11],[4,6],[5,7],[0,2],[1,3]];
const M1 = [[0,4],[1,5],[2,6],[3,7],[8,11],[9,10]];
const M2 = [[0,3],[1,2],[4,8],[5,9],[6,11],[7,10]];
const tabs = [[0,12],[1,12],[8,13],[9,13],[12,13],[12,13]];
const mother = A.slice(1).concat(B.slice(1),M1,M2,tabs);
assert.ok([A,B,M1,M2].every(M => isMatching(M,12)));
assert.ok(vertices(14).every(v => mother.filter(e => e.includes(v)).length===4));
assert.deepEqual(minCuts(mother,14),[6,6]);
const privateMasks = [15,255];
const remainingCuts = [M1,M2].map((M,i) => cut(mother,privateMasks[i] | (1<<12)) - cut(M.concat([[12,13]]),privateMasks[i] | (1<<12)));
assert.deepEqual(remainingCuts,[1,1]);
const pair = M1.concat(M2);
const reached = new Set([0]);
for (const u of reached) for (const e of pair) {
  if (e.includes(u)) reached.add(e.find(v => v !== u));
}
assert.equal(reached.size,12);
assert.ok(vertices(12).every(v => pair.filter(e => e.includes(v)).length===2));

const goodFactorization = [[10,11,0,2,3,4,26],[8,23,13,1,20,24,15],[22,9,12,18,7,25,5],[16,17,6,19,21,14,27]];
assert.deepEqual(goodFactorization.flat().slice().sort((a,b) => a-b),vertices(mother.length));
assert.ok(goodFactorization.every(row => isMatching(row.map(i => mother[i]),14)));
console.log(JSON.stringify({petersenMatchings:perfect.length,closureSeparates:true,strict4Graph:minCuts(mother,14),
  remainingCuts,blankPoolCycle:reached.size,oneFoldCertificate:true}));
