import assert from "node:assert/strict";

const rows = [0, 1, 2, 3, 4];
const pairs = rows.flatMap(i => rows.filter(j => i < j).map(j => [i, j]));
const layouts = [
  [[0,1,2],[0,3],[0,4],[1,3],[1,4],[2,3],[2,4]],
  [[0,1,2],[0,3,4],[1,3],[1,4],[2,3],[2,4],[0]],
];

const pack = layouts.map(sets => {
  const sols = [];
  function chooseUse(i, uses, counts) {
    if (i === sets.length) {
      if (rows.every(j => counts[j][j] >= 2)) sols.push(uses);
      return;
    }
    for (const pair of pairs) {
      const next = counts.map(row => row.slice());
      for (const j of pair) for (const cut of sets[i]) next[j][cut]++;
      if (rows.every(j => rows.every(c => j === c || next[j][c] <= 1))) {
        chooseUse(i + 1, [...uses, pair], next);
      }
    }
  }
  chooseUse(0, [], rows.map(() => rows.map(() => 0)));
  return {sets, sols};
});
assert.deepEqual(pack.map(layout => layout.sols.length), [12, 16]);

const duals = pack.map(({sets, sols}) => sols.map((uses, i) => {
  const lists = rows.map(cut => {
    const candidates = [];
    function chooseCoefficient(z, coeff) {
      if (z === sets.length) {
        if (rows.every(r => coeff.reduce((n, c, k) => n + (uses[k].includes(r) ? c : 0), 0)
          === (r === cut ? 2 : 0))) candidates.push(coeff);
        return;
      }
      for (const c of (sets[z].includes(cut) ? [0, 1] : [-1, 0, 1])) {
        chooseCoefficient(z + 1, [...coeff, c]);
      }
    }
    chooseCoefficient(0, []);
    return candidates;
  });
  return {i, lists};
}));

const partitions = [];
function partition(parts, largest) {
  if (parts.length === 5) { partitions.push(parts); return; }
  for (let g = 0; g <= largest + 1; g++) partition([...parts, g], Math.max(largest, g));
}
partition([], -1);
function masksFor(levels) {
  return levels.map(group => group.reduce((m, i) => m | 1 << i, 0));
}
function abstractGraphs(k) {
  const es = [];
  for (let i = 0; i < k; i++) for (let j = i + 1; j < k; j++) es.push([i,j]);
  const valid = [];
  for (let set = 0; set < 1 << es.length; set++) {
    const adj = Array(k).fill(0);
    for (const [i,[a,b]] of es.entries()) if (set >> i & 1) {
      adj[a] |= 1 << b; adj[b] |= 1 << a;
    }
    if (adj.some(r => r.toString(2).replaceAll("0","").length > 3)) continue;
    let ok = true;
    for (let a = 0; a < k; a++) for (let b = a + 1; b < k; b++) {
      if ((adj[a] >> b & 1) && (adj[a] & adj[b])) ok = false;
    }
    if (ok) valid.push(adj);
  }
  return valid;
}
function geometry(type) {
  const zGroups = pack[type].sets;
  const dMasks = masksFor(zGroups);
  const byCenter = [];
  for (const labels of partitions) {
    const k = Math.max(...labels) + 1;
    const group = [];
    for (let a = 0; a < k; a++) group.push(labels.flatMap((label,i) => label === a ? [i] : []));
    const centerMasks = masksFor(group);
    const endpoints = [{m:0,neg:0,pos:0,adj:[]}];
    for (const [i,sm] of centerMasks.entries()) for(let m=sm;m;m=(m-1)&sm) {
      endpoints.push({m,neg:0,pos:m,adj:[]},{m,neg:m,pos:0,adj:[]});
    }
    for(let a=0;a<k;a++)for(let b=0;b<k;b++)if(a!==b){
      for(let pm=centerMasks[a];pm;pm=(pm-1)&centerMasks[a]){
        for(let nm=centerMasks[b];nm;nm=(nm-1)&centerMasks[b]) endpoints.push({m:pm|nm,neg:nm,pos:pm,adj:[a,b]});
      }
    }
    const compatibility = dMasks.map(d => endpoints.flatMap((a,i) => endpoints.slice(i+1)
      .filter(b => (a.m ^ b.m) === d).map(b=>{
      const terms = labels.map((_,i) => ((d >> i & 1) - (a.pos >> i & 1) + (a.neg >> i & 1) - (b.pos >> i & 1) + (b.neg >> i & 1))/2);
      return {a,b,terms};
    })));
    let remaining=[];
    for(const use of duals[type]){
      let possible=0, ordered=0, last=0;
      function selectRows(i,allowed){
        if(i<5){
          for(const row of use.lists[i]){
            const next=allowed.map((list,j)=>list.filter(o=>o.terms[i]===row[j]));
            if(next.every(o=>o.length))selectRows(i+1,next);
          }return;
        }
        for(const adj of abstractGraphs(k)){
          const next=allowed.map(list=>list.filter(o=>[o.a,o.b].every(p=>!p.adj.length||adj[p.adj[0]]>>p.adj[1]&1)));
          if(next.some(x=>!x.length))continue;
          possible++;
          if(k===2){
            const low=centerMasks[0], high=centerMasks[1];
            function ordering(a,b){
              const A=a&low,B=b&low,C=a&high,D=b&high;
              return (A&B)===B&&(C&D)===C||(A&B)===A&&(C&D)===D;
            }
            function chooseEnds(j,mids,past){
              if(j===7){
                ordered++;
                const counts=new Map;
                for(const p of past){
                  if(!p.m)continue;
                  const s=p.pos+"|"+p.neg;
                  counts.set(s,(counts.get(s)??0)+1);
                }
                for(const [sig,number] of counts){
                  const [p,n]=sig.split("|").map(Number);
                  if(counts.has(n+"|"+p))continue;
                  if(n===0&&centerMasks.includes(p)&&number===1)continue;
                  return;
                }
                last++;
                return;
              }
              for(const {a,b} of next[j]){
                const visits=[a,b].filter(o=>o.adj.length).map(o=>o.m);
                if(visits.length===2&&!ordering(...visits))continue;
                if(visits.some(m=>mids.some(n=>!ordering(m,n))))continue;
                chooseEnds(j+1,[...mids,...visits],[...past,a,b]);
              }
            }chooseEnds(0,[],[]);
          }
        }
      }
      selectRows(0,compatibility);
      if(possible)remaining.push({index:use.i,possible,ordered,last});
    }
    if(remaining.length)byCenter.push({labels,remaining});
  }
  return byCenter;
}

const computed = [geometry(0), geometry(1)];
assert.deepEqual(computed.map(result => result.map(group => group.labels)), [
  [[0,0,0,1,1]],
  [[0,0,0,1,1],[0,1,1,0,0]],
]);
const layoutCounts = computed.map(result => result.map(({remaining}) => [
  remaining.length,
  remaining.reduce((sum, u) => sum + u.ordered, 0),
  remaining.reduce((sum, u) => sum + u.last, 0),
]));
assert.deepEqual(layoutCounts, [[[12,24,0]], [[6,92,0],[6,92,0]]]);


const edges = [[0,4],[0,5],[0,8],[1,3],[1,5],[1,7],[2,3],[2,4],[2,6],[3,8],[4,7],[5,6],[9,10],[11,12],[13,15],[13,17],[14,16],[14,17],[15,16],[6,9],[8,10],[7,11],[8,12],[9,16],[10,15],[11,15],[12,17],[4,13],[6,14]];
const x = [1,2,1,1,1,2,2,1,1,1,1,1,2,2,1,2,2,1,1,1,1,1,1,1,1,1,1,1,1];
const old = [[1,3,8,17,21,22,23,24,27],[1,5,6,16,19,20,25,26,27],[1,5,7,9,28,12,13,15,18],[2,4,6,10,28,12,13,15,18],[0,5,6,11,22,12,25,15,16]];
const W = [1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,1,2,1,0,1,1,1,0,1,1,0,1,0,0];
const cuts = [[21,22,23,24,27,28],[19,20,25,26,27,28]];
const cycle = [7,8,15,17,27,28];
const six = [[0,4,8,9,21,12,26,14,16],[0,5,6,11,20,23,13,14,17],[1,3,8,10,22,12,25,15,16],[1,5,7,9,19,24,13,15,16],[2,4,6,10,28,12,13,15,18],[2,5,6,27,11,12,13,17,18]];
function isMatching(row) {
  const vertices = row.flatMap(e => edges[e]);
  return vertices.length === 18 && new Set(vertices).size === 18;
}
function edgeCounts(matchings) {
  return edges.map((_, e) => matchings.filter(row => row.includes(e)).length);
}
function switchOnCycle(row) {
  return row.filter(e => !cycle.includes(e)).concat(cycle.filter(e => !row.includes(e)));
}
const newCenter = switchOnCycle(old[0]);
const newThird = switchOnCycle(old[2]);
assert.deepEqual(edgeCounts(old).map((v, e) => v + W[e]), x.map(v => 2 * v));
assert.deepEqual(edgeCounts([old[0], old[2]]), edgeCounts([newCenter, newThird]));
assert.ok([...old, newCenter, newThird, ...six].every(isMatching));
assert.deepEqual(cuts.map(c => c.filter(e => newThird.includes(e)).length), [1, 1]);
assert.ok(newThird.includes(27) && !newThird.includes(28));
assert.deepEqual(edgeCounts(six), edgeCounts([newThird, old[3], old[4]]).map((v, e) => v + W[e]));
assert.deepEqual(edgeCounts([newCenter, old[1], ...six]), x.map(v => 2 * v));

const mixedPool = [[5,12,36,47,89],[5,13,28,49,67],[16,2,34,57,89]];
const mixedCandidate = [5,12,34,67,89];
const oddCycles = [[13,36,16],[5,57,47,49,89,28,2]];
function perfectOnTen(row) {
  const vertices = row.flatMap(e => [Math.floor(e / 10), e % 10]);
  return vertices.length === 10 && new Set(vertices).size === 10;
}
assert.ok([...mixedPool, mixedCandidate].every(perfectOnTen));
assert.deepEqual([...mixedCandidate, ...oddCycles.flat()].sort((a, b) => a - b),
  mixedPool.flat().sort((a, b) => a - b));
for (const cycleEdges of oddCycles) {
  const vertices = cycleEdges.flatMap(e => [Math.floor(e / 10), e % 10]);
  const degree = v => vertices.filter(u => u === v).length;
  assert.ok(cycleEdges.length % 2 === 1 && vertices.every(v => degree(v) === 2));
}

console.log(JSON.stringify({layoutCounts, exactDoubleCover: true, mixedOddCycles: [3, 7]}));
