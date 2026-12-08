import assert from 'node:assert/strict';

// k = 2, r = 3. The support is a Petersen graph and three disjoint
// squares. Each square has unit edges on its designated phase and
// doubled edges on the other phase.
const petersen = [];
for (let i = 0; i < 5; i++) {
  petersen.push([i, (i + 1) % 5], [i + 5, ((i + 2) % 5) + 5], [i, i + 5]);
}

function perfectMatchings(edges, order) {
  const adjacent = Array.from({ length: order }, () => []);
  for (const [index, [a, b]] of edges.entries()) {
    adjacent[a].push([b, index]);
    adjacent[b].push([a, index]);
  }
  function search(remaining) {
    if (remaining === 0) return [[]];
    const firstBit = remaining & -remaining;
    const first = 31 - Math.clz32(firstBit);
    const result = [];
    for (const [other, edge] of adjacent[first]) {
      const bit = 1 << other;
      if (!(remaining & bit)) continue;
      for (const rest of search(remaining ^ firstBit ^ bit)) result.push([edge, ...rest]);
    }
    return result;
  }
  return search((1 << order) - 1);
}

const core = perfectMatchings(petersen, 10);
assert.equal(core.length, 6);
const incidencePairs = petersen.map((_, edge) => [...core.keys()].filter((i) => core[i].includes(edge)));
assert.ok(incidencePairs.every((pair) => pair.length === 2));
assert.equal(new Set(incidencePairs.map((pair) => pair.join(','))).size, 15);

// Every nonnegative decomposition of x, projected to the Petersen
// component, has total coefficient 1/2 on each of the six core
// matchings: their coefficient sums on each pair are all exactly one.
// This proves the global coefficient bound independently of this basis.
const squarePhase = (square, alternate) => {
  const start = petersen.length + 4 * square;
  const shift = Number(alternate);
  return [start + shift, start + 2 + shift];
};
const designatedGroups = [new Set([1, 2]), new Set([3, 4]), new Set([0, 2, 4])];
const saturated = core.slice(0, 3).map((matching, i) => [
  ...matching,
  ...designatedGroups.flatMap((_, square) => squarePhase(square, i !== 0)),
]);
const fractional = [...Array(6).keys()].map((index) => [
  ...core[3 + Math.floor(index / 2)],
  ...designatedGroups.flatMap((group, square) => squarePhase(square, !group.has(index))),
]);
const rows = [...saturated, ...fractional];
const weights = [...Array(petersen.length).fill(1), ...designatedGroups.flatMap(() => [1, 2, 1, 2])];
const coefficientsTimesSix = [3, 3, 3, 1, 2, 1, 2, 1, 2];
const actualTimesSix = weights.map((_, edge) => rows.reduce((weight, row, i) => {
  return weight + (row.includes(edge) ? coefficientsTimesSix[i] : 0);
}, 0));
assert.deepEqual(actualTimesSix, weights.map((weight) => 6 * weight));

// Full modular rank suffices for real independence. The prime five
// avoids the denominator-three system from the three square phases.
function rankModuloFive(vectors) {
  const matrix = vectors.map((vector) => [...vector]);
  const mod = (n) => ((n % 5) + 5) % 5;
  let rank = 0;
  for (let column = 0; column < matrix[0].length && rank < matrix.length; column++) {
    const pivot = matrix.findIndex((row, i) => i >= rank && row[column] !== 0);
    if (pivot < 0) continue;
    [matrix[rank], matrix[pivot]] = [matrix[pivot], matrix[rank]];
    for (let i = rank + 1; i < matrix.length; i++) {
      const multiplier = matrix[i][column];
      for (let j = column; j < matrix[i].length; j++) {
        matrix[i][j] = mod(matrix[rank][column] * matrix[i][j] - multiplier * matrix[rank][j]);
      }
    }
    rank++;
  }
  return rank;
}
const matrix = rows.map((row) => weights.map((_, edge) => Number(row.includes(edge))));
assert.equal(rankModuloFive(matrix), 9);
console.log({ degree: 3, faceDimension: 9, saturated: 3, fractional: 6, coefficientsTimesSix });
