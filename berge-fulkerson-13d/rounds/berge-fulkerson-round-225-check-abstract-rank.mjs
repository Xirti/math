import assert from 'node:assert/strict';

// An abstract constant-weight binary column family, with no claim that
// its columns form the perfect matchings of a graph. The coordinates are
// the fifteen lexicographically ordered old-column pairs.
const pairs = [];
for (let first = 0; first < 6; first++) {
  for (let second = first + 1; second < 6; second++) pairs.push([first, second]);
}
const newSupports = [
  [0, 1], [0, 2], [0, 3], [1, 2], [1, 3],
  [0], [0], [1], [3], [2], [2], [3], [1], [2], [3],
];
const rows = pairs.map(([first, second], index) => {
  const row = Array(10).fill(0);
  row[first] = row[second] = 1;
  for (const column of newSupports[index]) row[6 + column] = 1;
  return row;
});
const columns = [...Array(10).keys()].map((column) => rows.map((row) => row[column]));
assert.ok(columns.every((column) => column.reduce((sum, entry) => sum + entry, 0) === 5));
assert.ok(rows.every((row) => row.slice(0, 6).reduce((sum, entry) => sum + entry, 0) === 2));

function rankModulo(vectors, prime) {
  const matrix = vectors.map((vector) => [...vector]);
  const mod = (n) => ((n % prime) + prime) % prime;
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

// Starting with coefficients 1 on C and 0 on the E columns, add t/2
// times this unique relation to obtain every representation of 2x.
// Nonnegativity gives 0 <= t <= 2/3, hence all coefficients <= 1.
const relation = [-3, -1, -1, -1, -1, -1, 2, 2, 2, 2];
assert.ok(rows.every((row) => row.reduce((sum, entry, i) => sum + entry * relation[i], 0) === 0));
assert.equal(rankModulo(rows, 5), 9);
assert.equal(rankModulo(rows, 2), 9);
assert.equal(rankModulo(columns.slice(0, 6), 2), 5);

const covers = [];
for (let mask = 0; mask < (1 << columns.length); mask++) {
  const selected = [...columns.keys()].filter((column) => mask & (1 << column));
  if (selected.length !== 6) continue;
  if (rows.every((row) => selected.reduce((sum, column) => sum + row[column], 0) === 2)) {
    covers.push(selected);
  }
}
assert.deepEqual(covers, [[0, 1, 2, 3, 4, 5]]);

// An actual vertex would be incident to exactly three represented
// types: each type is in two of the six old matchings, which must
// each use one incident type. The new matchings must also each use one.
const vertexTriples = [];
for (let first = 0; first < rows.length; first++) {
  for (let second = first + 1; second < rows.length; second++) {
    for (let third = second + 1; third < rows.length; third++) {
      const triple = [first, second, third];
      if (columns.every((column) => triple.reduce((sum, edge) => sum + column[edge], 0) === 1)) {
        vertexTriples.push(triple.map((edge) => pairs[edge].join('')));
      }
    }
  }
}
assert.deepEqual(vertexTriples, [
  ['01', '23', '45'], ['02', '15', '34'], ['04', '13', '25'], ['05', '13', '24'],
]);
assert.ok(vertexTriples.every((triple) => !triple.includes('03')));
console.log({
  k: 2, degree: 3, realRank: 9, binaryRank: 9, exactCovers: covers.length,
  possibleGraphVertexTriples: vertexTriples.length,
});
