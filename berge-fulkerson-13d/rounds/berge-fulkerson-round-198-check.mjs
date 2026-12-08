import assert from "node:assert/strict";

const edges = [[0,2],[0,3],[1,2],[1,3],[2,3],[4,6],[4,7],[5,6],[5,7],[6,7],[0,6],[1,7],[2,4],[3,5],[0,8],[1,8],[4,9],[5,9],[8,9]];
const w = [1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2];
const F = [4,9];
const R = [10,11,12,13];
const P = [[0,3],[1,2]], Q = [[5,8],[6,7]];
const [B11,B12,B21,B22] = P.flatMap(L => Q.map(T => [...L,...T]));
const before = [B11,B12,B21,B22,R,R];
const after = [B12,B12,B21,B21,R,R];

function counts(rows) {
  return edges.map((_,e) => rows.filter(row => row.includes(e)).length);
}
const ends = row => row.flatMap(e => edges[e]);
function valid(row, order) {
  return ends(row).length === order && new Set(ends(row)).size === order;
}
assert.ok(before.every(row => valid(row,8) && ends(row).every(v => v<8)));
assert.ok(valid(F,4) && ends(F).every(v => [2,3,6,7].includes(v)));
assert.deepEqual(counts([F,F,...before]),w.map((x,i) => i<14?2*x:0));
assert.deepEqual(counts(before),counts(after));

let odd = Infinity, even = Infinity;
for (let mask=1; mask<1<<9; mask++) {
  const size = mask.toString(2).replaceAll("0","").length;
  const value = edges.reduce((acc,[a,b],i) => acc +
    (((mask>>a&1)!==(mask>>b&1))?w[i]:0),0);
  if (size%2 && size>1 && size<9) odd = Math.min(odd,value);
  if (size%2===0 && size>=4 && size<=6) even = Math.min(even,value);
}
assert.equal(odd,6);
assert.equal(even,6);
for (let a=0;a<10;a++) {
  assert.equal(edges.reduce((d,uv,i)=>d+(uv.includes(a)?w[i]:0),0),4);
}
const fullCover = [[0,3,5,8,18],[1,11,12,7,18],[14,2,13,16,9],[10,15,4,6,17]];
assert.ok(fullCover.every(row => valid(row,10)));
assert.deepEqual(counts(fullCover),w);

function links(rows) {
  const support = new Set(rows.flat());
  const seen = new Set([0,1]);
  for (const v of seen) for (const e of support) {
    const [a,b] = edges[e];
    if (v === a) seen.add(b);
    if (v === b) seen.add(a);
  }
  return seen.has(4)||seen.has(5);
}
function removeEven(rows) {
  const circuits = [];
  for (let mask=1;mask<1<<rows.length;mask++) {
    const deletion = rows.filter((_,i) => (mask>>i&1)!==0);
    if (counts(deletion).some(n=>n%2)) continue;
    const remaining = rows.filter((_,i) => (mask>>i&1)===0);
    circuits.push([mask,links([F,F,...remaining])]);
  }
  return circuits;
}
assert.deepEqual(removeEven(before),[[15,false],[48,false],[63,false]]);
const changed = removeEven(after);
assert.equal(changed.length,7);
assert.ok(changed.some(([mask,safe]) => mask===3 && safe));
assert.ok(links([F,F,...before]));
console.log(JSON.stringify({odd,even,parityNullityBefore:2,parityNullityAfter:3,
  before:removeEven(before),after:changed,verifiedOneCover:true}));
