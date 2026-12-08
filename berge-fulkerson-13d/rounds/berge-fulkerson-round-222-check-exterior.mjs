import assert from 'node:assert/strict';

// Round 222, six exterior vertices. The other two exterior vertices
// are u and v, whose heavy edge forms a separate pair. In W, a fixed
// heavy perfect matching N gives three typed edges. There are at most
// two additional positive types, and the total Y[W] edge weight is 7.
const pairs = [[0, 1], [2, 3], [4, 5]];
const vertexCount = 6;
const available = [];
for (let a = 0; a < vertexCount; a++) {
  for (let b = a + 1; b < vertexCount; b++) {
    if (!pairs.some(([u, v]) => a === u && b === v)) available.push([a, b]);
  }
}

const mates = Array(vertexCount);
for (const [a, b] of pairs) {
  mates[a] = b;
  mates[b] = a;
}

function* additionalTypes(total) {
  if (total === 0) yield [];
  if (total >= 1 && total <= 2) {
    for (const edge of available) yield [[...edge, total]];
  }
  for (let i = 0; i < available.length; i++) {
    for (let j = i + 1; j < available.length; j++) {
      for (const weight of [1, 2]) {
        const other = total - weight;
        if (other >= 1 && other <= 2) {
          yield [[...available[i], weight], [...available[j], other]];
        }
      }
    }
  }
}

// Start and finish on edges of N. The unmatched exterior endpoint
// at each end can be covered by a leg into its corresponding wing.
function reachableByAlternatingPath(start, target, extraEdges) {
  function walk(vertex, seen) {
    const mate = mates[vertex];
    if (mate === target) return true;
    for (const [a, b] of extraEdges) {
      let next;
      if (a === mate) next = b;
      else if (b === mate) next = a;
      else continue;
      const nextMate = mates[next];
      if (seen.has(next) || seen.has(nextMate)) continue;
      if (walk(next, new Set([...seen, next, nextMate]))) return true;
    }
    return false;
  }
  return walk(start, new Set([start, mates[start]]));
}

const counts = {};
let admissibleProfiles = 0;
let degreeThreeTriangles = 0;
for (const a of [1, 2, 3]) {
  for (const b of [1, 2, 3]) {
    for (const c of [1, 2, 3]) {
      const weights = [a, b, c];
      const matching = pairs.map(([u, v], i) => [u, v, weights[i]]);
      for (const extras of additionalTypes(7 - a - b - c)) {
        const support = [...matching, ...extras];
        const degree = Array(vertexCount).fill(0);
        for (const [u, v, weight] of support) {
          degree[u] += weight;
          degree[v] += weight;
        }
        if (degree.slice().sort().join('') !== '122333') continue;

        admissibleProfiles++;
        const start = degree.indexOf(1);
        const bridges = degree.map((weight, vertex) => ({ weight, vertex }))
          .filter(entry => entry.weight === 2)
          .map(entry => entry.vertex);
        assert.equal(bridges.length, 2);
        const reachable = bridges.filter(
          vertex => reachableByAlternatingPath(start, vertex, extras),
        ).length;
        const matchingProfile = weights.slice().sort().join('');
        const extraProfile = extras.map(edge => edge[2]).sort().join('');
        const key = `${matchingProfile}/${extraProfile}/${reachable}`;
        counts[key] = (counts[key] ?? 0) + 1;

        if (reachable < 2) {
          // Weighted degree 3 in Y[W] means no simple-degree excess and
          // no cheap bridge. These three vertices are cubic in H.
          const triangle = degree.map((weight, vertex) => ({ weight, vertex }))
            .filter(entry => entry.weight === 3)
            .map(entry => entry.vertex);
          assert.equal(triangle.length, 3);
          const [u, v, w] = triangle;
          const has = (x, y) => support.some(([p, q]) =>
            (p === x && q === y) || (p === y && q === x),
          );
          assert(has(u, v) && has(v, w) && has(w, u));
          degreeThreeTriangles++;
        }
      }
    }
  }
}

assert.equal(admissibleProfiles, 168);
assert.equal(degreeThreeTriangles, 12);
assert.deepEqual(counts, {
  '112/12/2': 48,
  '113/11/2': 12,
  '122/11/0': 12,
  '122/11/2': 72,
  '123/1/2': 24,
});
console.log(JSON.stringify({ admissibleProfiles, degreeThreeTriangles, counts }, null, 2));
