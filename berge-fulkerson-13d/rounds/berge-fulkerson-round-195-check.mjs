import assert from "node:assert/strict";

const symbols = [0,1,2,3];
const types = symbols.flatMap(a => symbols.filter(b => b >= a).map(b => [a,b]));
function bitOf(a,b) {
  return 1 << types.findIndex(([p,q]) => p === Math.min(a,b) && q === Math.max(a,b));
}
const dumbbells = types.filter(([a,b]) => a !== b).map(([a,b]) =>
  bitOf(a,a) | bitOf(a,b) | bitOf(b,b),
);
function has(s,a,b) {
  return (s & bitOf(a,b)) !== 0;
}
function valid(s) {
  for (const a of symbols) {
    const neighbours = symbols.filter(b => has(s,a,b));
    if (neighbours.length === 1) return false;
    if (neighbours.length === 2 && has(s,a,a)) {
      const b = neighbours.find(b => b !== a);
      if (!has(s,b,b)) return false;
    }
  }
  return true;
}
const spectra = Array.from({length:(1 << types.length)-1}, (_,i) => i+1).filter(valid);
assert.equal(spectra.length,277);
let largestCommonTests = 0;
let disjoint = 0;
for (const [i,a] of spectra.entries()) {
  for (const b of spectra.slice(i+1)) {
    if (a & b) continue;
    disjoint++;
    assert.ok(dumbbells.some(d => (a&d) === d || (b&d) === d));
    const commonTests = dumbbells.filter(d => (a&d) !== 0 && (b&d) !== 0).length;
    largestCommonTests = Math.max(largestCommonTests,commonTests);
  }
}
assert.equal(largestCommonTests,4);

const onlyPairCompletions = dumbbells.slice(0,3);
const first = bitOf(0,0) | bitOf(0,1) | bitOf(0,2) | bitOf(1,2);
const second = bitOf(1,1) | bitOf(1,3) | bitOf(2,2) | bitOf(2,3) | bitOf(3,3);
assert.ok(valid(first) && valid(second) && !(first&second));
assert.ok(onlyPairCompletions.every(d => (first&d) !== 0 && (second&d) !== 0));
console.log(JSON.stringify({spectra:spectra.length,disjoint,largestCommonTests,
  pairCompletionsAloneSuffice:false}));
