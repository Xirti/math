import assert from 'node:assert/strict';
import { bipartiteQuotients } from './berge-fulkerson-round-226-check-bipartite-quotients.mjs';
import { triangleFreeNonbipartiteQuotients } from './berge-fulkerson-round-226-check-triangle-free-quotients.mjs';
import { triangleQuotients } from './berge-fulkerson-round-226-triangle-quotients.mjs';
import { hasSafeMatching } from './berge-fulkerson-round-226-check-triangle-quotients.mjs';

// With no seams, the mother graph is the simple four-regular quotient.
// Enumerate its perfect matchings and test the cubic residual directly.
const families = [
  ['bipartite', bipartiteQuotients()],
  ['triangle-free nonbipartite', triangleFreeNonbipartiteQuotients()],
  ['triangle-bearing', triangleQuotients().representatives],
];
const result = families.map(([family, quotients]) => {
  const stats = { family, quotients: quotients.length, perfectMatchingsTested: 0 };
  for (const [index, quotient] of quotients.entries()) {
    const unsplit = Array(quotient.length).fill(0);
    assert(hasSafeMatching(quotient, unsplit, stats), JSON.stringify({ family, index, quotient }));
  }
  return stats;
});
assert.deepEqual(result, [
  { family: 'bipartite', quotients: 4, perfectMatchingsTested: 4 },
  { family: 'triangle-free nonbipartite', quotients: 8, perfectMatchingsTested: 8 },
  { family: 'triangle-bearing', quotients: 1342, perfectMatchingsTested: 1343 },
]);
console.log(JSON.stringify(result, null, 2));
