import assert from "node:assert/strict";

const baseTable = [[0,4,1,16],[0,5,1,7],[0,8,1,8],[1,3,1,1],[1,5,1,8],[1,7,1,22],[2,3,1,26],[2,4,1,4],[2,6,1,1],[3,8,1,4],[4,7,1,8],[5,6,1,16],[9,11,0,20],[9,13,1,8],[10,13,2,18],[11,12,1,8],[12,13,0,5],[14,15,1,28],[16,17,2,12],[6,14,1,2],[10,14,1,1],[8,15,1,2],[11,15,1,1],[7,16,1,1],[11,17,1,2],[8,17,0,17],[12,16,0,18],[4,9,0,3],[6,10,0,12],[9,12,2,0]];
const donorTable = [[0,4,1,16],[0,5,1,7],[0,8,1,8],[1,3,1,1],[1,5,1,8],[1,7,1,22],[2,3,1,26],[2,4,1,4],[2,6,1,1],[3,8,1,4],[4,7,1,8],[5,6,1,16],[9,11,0,20],[9,12,1,8],[9,13,2,0],[10,13,1,16],[11,12,2,0],[11,13,0,10],[12,13,0,5],[14,15,1,28],[16,17,2,12],[6,14,1,2],[10,14,1,1],[8,15,1,2],[11,15,1,1],[7,16,1,1],[10,17,1,2],[8,17,0,17],[12,16,0,18],[4,9,0,3],[6,10,0,12]];
const baseColoring = [[1,5,7,9,19,29,14,22,18],[0,5,6,11,25,12,14,26,17],[1,3,8,10,21,13,20,15,18],[2,4,6,27,28,23,24,16,17]];
const donorColoring = [[1,3,8,10,23,12,22,18,20],[2,5,6,29,11,26,17,28,19],[0,4,6,21,25,27,13,15,24],[1,5,7,9,30,14,16,19,20]];

function piece(table, first, rowLabels, coloring, colorLabels) {
  return table.map(([a,b,W,bitRows], i) => {
    const rows = rowLabels.filter((_, j) => bitRows >> j & 1).sort((p,q) => p - q);
    const colors = colorLabels.filter((_, j) => coloring[j].includes(i)).sort((p,q) => p - q);
    return {a:a+first, b:b+first, W, rows, x:(W+rows.length)/2, colors};
  });
}
const first = piece(baseTable, 0, [0,1,2,3,4], baseColoring, [0,1,2,3]);
const second = piece(donorTable, 18, [2,3,0,1,4], donorColoring, [1,3,2,0]);
const third = piece(baseTable, 36, [0,4,2,3,1], baseColoring, [0,1,2,3]);

function vertices(edges) {
  return new Set(edges.flatMap(({a,b}) => [a,b]));
}
function checkRows(edges, key, n, number) {
  for (let j = 0; j < number; j++) {
    const row = edges.filter(edge => edge[key].includes(j));
    assert.equal(row.length, n / 2);
    assert.equal(vertices(row).size, n);
  }
}
function checkDegrees(edges, n) {
  const keys = new Set();
  for (const {a,b,x,W,rows,colors} of edges) {
    assert.ok(a !== b && x > 0 && Number.isInteger(x));
    const key = [Math.min(a,b),Math.max(a,b)].join(",");
    assert.ok(!keys.has(key));
    keys.add(key);
    assert.equal(2*x,W+rows.length);
    assert.equal(colors.length,x);
  }
  for (const v of vertices(edges)) {
    const star = edges.filter(({a,b}) => a === v || b === v);
    assert.ok(star.length >= 3);
    assert.equal(star.reduce((sum,e) => sum + e.x, 0),4);
    assert.equal(star.reduce((sum,e) => sum + e.W, 0),3);
  }
  checkRows(edges,"rows",n,5);
  checkRows(edges,"colors",n,4);
}
function checkInputCuts(edges, first) {
  let evenX = Infinity, nontrivialOddX = Infinity, oddW = Infinity;
  for (let mask = 1; mask < (1<<17); mask++) {
    const size = mask.toString(2).replaceAll("0","").length;
    const cross = edges.filter(({a,b}) => (mask>>(a-first)&1) !== (mask>>(b-first)&1));
    const cutX = cross.reduce((sum,e) => sum + e.x, 0);
    if (size % 2 === 0) evenX = Math.min(evenX,cutX);
    else {
      oddW = Math.min(oddW,cross.reduce((sum,e) => sum + e.W, 0));
      if (size > 1 && size < 17) nontrivialOddX = Math.min(nontrivialOddX,cutX);
    }
  }
  assert.deepEqual([evenX,nontrivialOddX,oddW],[4,6,3]);
}
function checkConnectedReserve(edges, excluded) {
  const verts = vertices(edges);
  const visited = new Set([verts.values().next().value]);
  for (const u of visited) for (const edge of edges) {
    if (edge === excluded || edge.W === 0) continue;
    if (u === edge.a) visited.add(edge.b);
    if (u === edge.b) visited.add(edge.a);
  }
  assert.equal(visited.size,verts.size);
}
function find(edges, [u,v]) {
  const answer = edges.find(({a,b}) => (a===u && b===v) || (a===v && b===u));
  assert.ok(answer);
  return answer;
}
function splice(G,H,active,passive,otherActive,otherPassive) {
  assert.equal(new Set([...active,...passive]).size,4);
  assert.equal(new Set([...otherActive,...otherPassive]).size,4);
  const a = find(G,active), b = find(G,passive);
  const c = find(H,otherActive), d = find(H,otherPassive);
  for (const e of [a,c]) assert.deepEqual([e.x,e.W,e.rows],[1,0,[2,3]]);
  for (const e of [b,d]) assert.deepEqual([e.x,e.W,e.rows],[1,2,[]]);
  assert.deepEqual(a.colors,c.colors);
  assert.deepEqual(b.colors,d.colors);
  checkConnectedReserve(G,b);
  checkConnectedReserve(H,d);
  const newEdges = active.map((u,j) => ({...a,a:u,b:otherActive[1-j]}))
    .concat(passive.map((u,j) => ({...b,a:u,b:otherPassive[j]})));
  return G.filter(e => e !== a && e !== b).concat(H.filter(e => e !== c && e !== d),newEdges);
}

for (const [j,G] of [first,second,third].entries()) {
  checkDegrees(G,18);
  checkInputCuts(G,18*j);
}
const join = splice(first,second,[6,10],[9,12],[22,27],[29,30]);
const G = splice(join,third,[6,27],[9,29],[42,46],[45,48]);
checkDegrees(G,54);
checkConnectedReserve(G);
const cuts = [[0,[14,15]],[0,[16,17]],[18,[14,15]],[18,[16,17]],[36,[16,17]]].map(
  ([start,B]) => {
    const shore = new Set([0,1,2,3,4,5,6,7,8,...B].map(v => v+start));
    return G.filter(({a,b}) => shore.has(a) !== shore.has(b));
  },
);
for (const [i,cut] of cuts.entries()) {
  assert.equal(cut.length,6);
  assert.ok(cut.every(e => e.x === 1));
  assert.equal(cut.reduce((sum,e) => sum + e.W,0),3);
  for (let j = 0; j < 5; j++) assert.equal(cut.filter(e => e.rows.includes(j)).length,i===j?5:1);
}
assert.deepEqual(cuts[0].filter(e => cuts[1].includes(e)).map(({a,b}) => [a,b]),[[4,9],[6,46]]);
const baseBoundary = G.filter(({a,b}) => (a < 18) !== (b < 18));
assert.equal(baseBoundary.length,4);
assert.deepEqual(baseBoundary.filter(e => e.rows.length > 0).map(({a,b}) => [a,b]),[[10,22],[6,46]]);
assert.deepEqual(baseBoundary.filter(e => e.W > 0).map(({a,b}) => [a,b]),[[12,30],[9,45]]);
assert.equal(G.length,91);
assert.equal(vertices(G).size,54);
console.log(JSON.stringify({privateCuts:cuts.length, order:54, coneDimension:38,
  connectedReserve:true, oneCover:true, obstructionProjection:"Round 193"}));
