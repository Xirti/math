import assert from "node:assert/strict";

const Y = [[0,6],[2,8],[3,9],[4,10],[0,1],[1,2],[3,5],[5,4],[6,7],[7,9],[8,11],[11,10]];
const Z = [[1,7],[2,8],[3,9],[4,10],[1,3],[2,5],[5,0],[0,4],[7,8],[9,11],[11,6],[6,10]];
const n = 12;
const vertices = Array.from({length:n}, (_,i) => i);
const full = (1 << n) - 1;
const has = (mask,v) => Boolean(mask & (1 << v));
const pop = mask => mask.toString(2).replaceAll("0","").length;
const cross = (mask, [a,b]) => has(mask,a) !== has(mask,b);
const star = (edges,v) => edges.filter(edge => edge.includes(v)).length;
const cut = (edges, shore) => edges.filter(edge => cross(shore,edge)).length;
const key = edges => edges.map(([a,b]) => [Math.min(a,b),Math.max(a,b)].join(",")).sort().join("|");
const shore = mask => vertices.filter(v => has(mask,v));

function minCut(edges,n,eligible) {
  let best = Infinity;
  for (let mask=1; mask < (1<<(n-1)); mask++) {
    if (eligible(pop(mask))) best = Math.min(best,cut(edges,mask));
  }
  return best;
}

function mixes(mask) {
  for (const source of [Y,Z]) assert.equal(cut(source,mask),4);
  const real = source => source.slice(1);
  const parts = [Y,Z].map(source => real(source).filter(e => cross(mask,e)));
  const available = parts.flat();
  const demand = vertices.map(v => star(parts[has(mask,v)?0:1],v));
  const endpoint = (edge,inside) => edge.find(v => has(mask,v) === inside);
  const newVirtual = [[endpoint(Y[0],true),endpoint(Z[0],false)],
    [endpoint(Z[0],true),endpoint(Y[0],false)]];
  const ins = (source,inside) => real(source).filter(edge => edge.every(v => has(mask,v) === inside));
  const data = new Map();
  for (let i=0; i < (1<<available.length); i++) {
    const first = available.filter((_,j) => has(i,j));
    if (!vertices.every(v => star(first,v) === demand[v])) continue;
    const second = available.filter((_,j) => !has(i,j));
    const R = [newVirtual[0],...ins(Y,true),...ins(Z,false),...first];
    const S = [newVirtual[1],...ins(Z,true),...ins(Y,false),...second];
    assert.ok([R,S].every(graph => vertices.every(v => star(graph,v) === 2)));
    assert.equal(key(R.slice(1).concat(S.slice(1))),key(real(Y).concat(real(Z))));
    data.set(key(R),[R,S]);
  }
  return [...data.values()];
}

function failuresByPortPairs(edges,mask) {
  const boundary = edges.filter(e => cross(mask,e));
  assert.equal(boundary.length,4);
  function signatures(side) {
    const internal = edges.filter(edge => edge.every(v => has(side,v)));
    const ports = boundary.map(edge => edge.find(v => has(side,v)));
    const signature = {odd:new Set(),even:new Set()};
    for (let subset=side; subset; subset = (subset-1)&side) {
      const state = ports.reduce((m,v,i) => m | (has(subset,v) ? 1<<i : 0),0);
      if (pop(state) !== 2 || cut(internal,subset) !== 0) continue;
      signature[pop(subset)%2 ? "odd" : "even"].add(Math.min(state,state^15));
    }
    assert.ok(new Set([...signature.odd,...signature.even]).size <= 1);
    return signature;
  }
  const a = signatures(mask);
  const b = signatures(full^mask);
  return [...a.odd].some(p => b.even.has(p)) || [...b.odd].some(p => a.even.has(p));
}

const mother = [Y,Z].flatMap(G => G.slice(1)).concat([[0,12],[6,12],[1,13],[7,13],[12,13],[12,13]]);
assert.ok(Array.from({length:14},(_,v) => star(mother,v)).every(d => d === 4));
assert.equal(minCut(mother,14,s => s%2===1 && s>1 && s<13),6);
assert.equal(minCut(mother,14,s => s%2===0 && s>=4 && s<=10),6);
assert.equal(mother.length,28);
for (const G of [Y,Z]) {
  assert.ok(vertices.every(v => star(G,v) === 2));
  assert.equal(minCut(G,12,s => s%2===1),2);
}

const bad = mixes(63);
const selectable = mixes(51);
assert.equal(bad.length,1);
assert.equal(selectable.length,2);
function verifyOutcomes(mixed, mask) {
  return mixed.map(pair => pair.map(G => {
    const min = minCut(G,12,s => s%2===1);
    assert.equal(failuresByPortPairs(G,mask),min < 2);
    return min;
  })).sort((a,b) => a[0]-b[0] || a[1]-b[1]);
}
assert.deepEqual(verifyOutcomes(bad,63),[[0,0]]);
assert.deepEqual(verifyOutcomes(selectable,51),[[0,0],[2,2]]);
const chosen = selectable.find(pair => pair.every(G => minCut(G,12,s => s%2===1) === 2));
assert.ok(chosen);
const repaired = chosen.map(G => {
  const [a,b] = G[0];
  const v0 = [0,6].includes(a) ? a : b;
  const v1 = v0 === a ? b : a;
  return G.slice(1).concat([[v0,12],[v1,13],[12,13]]);
});
assert.equal(key(repaired.flat()),key(mother));
assert.ok(repaired.every(G => minCut(G,14,s => s%2===1) === 2));
console.log(JSON.stringify({badShore:shore(63),goodShore:shore(51),bad:verifyOutcomes(bad,63),
  selectable:verifyOutcomes(selectable,51),reconstructedLowerDegrees:[2,2]}));
