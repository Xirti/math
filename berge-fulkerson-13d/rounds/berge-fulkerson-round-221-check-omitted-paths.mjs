import assert from 'node:assert/strict';

// Round 221. Both outer blocks are four-vertex paths. The left active
// cubic pool omits its last outer edge and consists of an odd Petersen
// subdivision and disjoint tripled pairs. In the old support these pairs
// form the interior of a single ear. Counts retain labelled repeats.

function verifyMissing() {
  const PE = [];
  for (let i = 0; i < 5; i++) {
    PE.push([i, (i + 1) % 5], [i + 5, 5 + (i + 2) % 5], [i, i + 5]);
  }

  // The largest labelled mother support has 24 vertices. Both the
  // vertex-set masks and the five-bit endpoint encodings fit in this bound.
  const edgeKey = (a, b) => a < b ? a * 32 + b : b * 32 + a;

  function matchings(vertices, edges) {
    const neighbors = Array.from({ length: 32 }, () => []);
    for (const [a, b] of edges) {
      neighbors[a].push(b);
      neighbors[b].push(a);
    }

    const all = [];
    const chosen = [];

    function visit(remaining) {
      if (!remaining) {
        all.push(chosen.slice());
        return;
      }

      // Branch at an unmatched vertex with the fewest available neighbors.
      let first = -1;
      let minDegree = 32;
      for (let mask = remaining; mask; mask &= mask - 1) {
        const vertex = 31 - Math.clz32(mask & -mask);
        const degree = neighbors[vertex].reduce(
          (count, neighbor) => count + ((remaining >>> neighbor) & 1), 0,
        );
        if (!degree) return;
        if (degree < minDegree) {
          first = vertex;
          minDegree = degree;
          if (degree === 1) break;
        }
      }

      for (const neighbor of neighbors[first]) {
        if (!((remaining >>> neighbor) & 1)) continue;
        chosen.push(edgeKey(first, neighbor));
        visit(remaining ^ (1 << first) ^ (1 << neighbor));
        chosen.pop();
      }
    }

    visit(vertices.reduce((mask, vertex) => mask | (1 << vertex), 0));
    return all;
  }

  const P = matchings(Array.from({ length: 10 }, (_, i) => i), PE);
  const pe1 = PE.findIndex(([a, b]) => edgeKey(a, b) === edgeKey(0, 1));
  const pe4 = PE.findIndex(([a, b]) => edgeKey(a, b) === edgeKey(0, 4));
  const stats = {
    skeletons: 0, smallValid: 0, weights: 0, badWeights: 0,
    coverWeights: 0, covered: 0, misses: [], groups: {},
  };

  function population(mask) {
    let size = 0;
    for (; mask; mask &= mask - 1) size++;
    return size;
  }

  function tightSupport(order, edges, checkThreeSeparators) {
    const adj = Array(order).fill(0);
    for (const [u, v] of edges) {
      adj[u] |= 1 << v;
      adj[v] |= 1 << u;
    }

    // Round 206 requires at least four outside neighbors for every pair
    // and at least five outgoing edge types for every triple.
    for (let i = 0; i < order; i++) {
      for (let j = 0; j < i; j++) {
        const outside = (adj[i] | adj[j]) & ~((1 << i) | (1 << j));
        if (population(outside) < 4) return false;
        for (let k = 0; k < j; k++) {
          const internal = ((adj[i] >>> j) & 1) + ((adj[i] >>> k) & 1) +
            ((adj[j] >>> k) & 1);
          const width = population(adj[i]) + population(adj[j]) +
            population(adj[k]) - 2 * internal;
          if (width < 5) return false;
        }
      }
    }

    if (!checkThreeSeparators) return true;

    const full = (1 << order) - 1;
    for (let i = 0; i < order; i++) {
      for (let j = 0; j < i; j++) {
        for (let k = 0; k < j; k++) {
          let remaining = full ^ ((1 << i) | (1 << j) | (1 << k));
          const componentSizes = [];
          while (remaining) {
            let pending = remaining & -remaining;
            let size = 0;
            while (pending) {
              const bit = pending & -pending;
              const vertex = 31 - Math.clz32(bit);
              pending ^= bit;
              remaining ^= bit;
              pending |= adj[vertex] & remaining;
              size++;
            }
            componentSizes.push(size);
            if (componentSizes.length > 2) return false;
          }
          if (componentSizes.length === 2 && Math.min(...componentSizes) > 1) {
            return false;
          }
        }
      }
    }
    return true;
  }

  function mateRow(edges, order) {
    const mates = Array(order).fill(-1);
    for (const edge of edges) {
      const a = edge >>> 5;
      const b = edge & 31;
      mates[a] = b;
      mates[b] = a;
    }
    assert(!mates.includes(-1));
    return mates;
  }
  // The distinguished branch is 0, and its two incident port paths
  // start in the 01 and 04 directions. The local Petersen stabilizer
  // permits both choices. Each receives a double-edge subdivision.
  for (const extra of [-1, ...PE.map((_, i) => i)]) {
    for (const earPairs of extra < 0 ? [1, 2] : [1]) {
      let next = 10;
      const weightedK = [];
      const paths = [];
      let firstTip;
      let innerTip;
      for (const [i, endpoints] of PE.entries()) {
        let [a, b] = endpoints;
        const isPortPath = i === pe1 || i === pe4;
        if (isPortPath && a !== 0) [a, b] = [b, a];
        const subdivisions = Number(isPortPath) + Number(i === extra);
        const interior = Array.from({ length: 2 * subdivisions }, () => next++);
        const vertices = [a, ...interior, b];
        if (i === pe1) firstTip = vertices[1];
        if (i === pe4) innerTip = vertices[1];
        const edges = vertices.slice(1).map(
          (vertex, index) => [vertices[index], vertex, 1 + index % 2],
        );
        weightedK.push(...edges);
        paths.push(edges);
      }

      const kOrder = next;
      const earVertices = Array.from({ length: 2 * earPairs }, () => next++);
      const L = [firstTip, 0, innerTip, earVertices[0]];
      for (let w = 0; w < kOrder; w++) {
        if (L.includes(w)) continue;

        const ear = [innerTip, ...earVertices, w];
        const earWeights = ear.slice(1).map(
          (vertex, index) => [ear[index], vertex, index % 2 === 1 ? 3 : 0],
        );
        const H = [...weightedK, ...earWeights];
        const M = Array.from({ length: next }, (_, i) => i).filter(v => !L.includes(v));
        const middle = new Set(M);
        const ME = H.filter(([a, b]) => middle.has(a) && middle.has(b));
        const mpm = matchings(M, ME);
        if (!mpm.length) continue;
        assert(mpm.length <= 2);

        const R = [next, next + 1, next + 2, next + 3];
        const u = next + 4;
        const v = next + 5;
        const rightPath = R.slice(1).map((vertex, i) => [R[i], vertex]);
        const mother0 = [
          ...H, ...rightPath, [u, v],
          [u, L[0]], [u, L[3]], [v, R[0]], [v, R[3]],
        ];
        const degree = Array(next + 6).fill(0);
        for (const [a, b] of mother0) {
          degree[a]++;
          degree[b]++;
        }

        const need = M.map(vertex => Math.max(3 - degree[vertex], 0));
        if (need.reduce((a, b) => a + b, 0) > 4) continue;
        stats.skeletons++;

        const leftRows = P.map(pm => {
          const projected = new Set(pm);
          const lifted = [];
          for (const [index, path] of paths.entries()) {
            const chosen = projected.has(edgeKey(...PE[index]));
            for (const [type, edge] of path.entries()) {
              if ((type % 2 === 0) === chosen) lifted.push(edgeKey(...edge));
            }
          }
          for (const [a, b, weight] of earWeights) {
            if (weight === 3) lifted.push(edgeKey(a, b));
          }
          lifted.push(edgeKey(R[0], R[1]), edgeKey(R[2], R[3]));
          return mateRow(lifted, next + 4);
        });

        // For fixed cut types the four nontree weights determine the
        // tree weights, by eliminating leaves in reverse DFS order.
        const middleAdj = Array.from({ length: next }, () => []);
        for (const [i, [a, b]] of ME.entries()) {
          middleAdj[a].push([b, i]);
          middleAdj[b].push([a, i]);
        }
        const seen = new Set();
        const order = [];
        const tree = new Set();
        const parent = [];
        function visit(vertex) {
          seen.add(vertex);
          order.push(vertex);
          for (const [neighbor, i] of middleAdj[vertex]) {
            if (seen.has(neighbor)) continue;
            tree.add(i);
            parent[neighbor] = [vertex, i];
            visit(neighbor);
          }
        }
        visit(M[0]);
        const cycleEdges = ME.map((_, i) => i).filter(i => !tree.has(i));
        assert.equal(order.length, M.length);
        assert.equal(cycleEdges.length, 4);

        const attachments = [];
        function attach(deficits, position) {
          if (position !== 4) {
            for (const [i, vertex] of M.entries()) {
              const remaining = deficits.slice();
              if (remaining[i]) remaining[i]--;
              if (remaining.reduce((a, b) => a + b, 0) > 3 - position) continue;
              attachments.push(vertex);
              attach(remaining, position + 1);
              attachments.pop();
            }
            return;
          }

          const cut = R.map((vertex, i) => [vertex, attachments[i]]);
          const mother = [...mother0, ...cut];
          if (!tightSupport(next + 6, mother, false)) return;
          stats.smallValid++;
          let separatorFree;

          // Reflection of the right path covers the other omitted-edge
          // orientation. These are all weight profiles in Round 220.
          const profiles = [
            [[1, 1, 1], [2, 1, 1, 2]],
            [[1, 1, 0], [2, 1, 2, 3]],
          ];
          for (const [pathWeights, cutWeights] of profiles) {
            const weights = Array(ME.length).fill(0);
            const key = `${M.length}/${pathWeights.join('')}`;
            const group = stats.groups[key] ??= {
              weights: 0, withCover: 0, separator: 0,
              switchByZeroCount: [0, 0, 0, 0], miss: 0,
            };

            function assignWeights(position) {
              if (position !== 4) {
                for (let weight = 0; weight <= 3; weight++) {
                  weights[cycleEdges[position]] = weight;
                  assignWeights(position + 1);
                }
                return;
              }

              const degreeLeft = Array(next).fill(3);
              for (const [i, vertex] of attachments.entries()) {
                degreeLeft[vertex] -= cutWeights[i];
              }
              if (M.some(vertex => degreeLeft[vertex] < 0)) return;
              for (const i of cycleEdges) {
                const [a, b] = ME[i];
                degreeLeft[a] -= weights[i];
                degreeLeft[b] -= weights[i];
                if (degreeLeft[a] < 0 || degreeLeft[b] < 0) return;
              }
              for (let i = order.length - 1; i > 0; i--) {
                const vertex = order[i];
                const [previous, edge] = parent[vertex];
                const weight = degreeLeft[vertex];
                if (weight < 0 || weight > 3) return;
                weights[edge] = weight;
                degreeLeft[previous] -= weight;
              }
              if (degreeLeft[order[0]] !== 0) return;

              // Rounds 215 and 217 force every middle type to be
              // supported by at least one active pool.
              if (weights.some((weight, i) => weight === 0 && ME[i][2] === 0)) {
                return;
              }

              const edges = [
                ...ME.map(([a, b], i) => [a, b, weights[i]]),
                ...rightPath.map(([a, b], i) => [a, b, pathWeights[i]]),
                ...cut.map(([a, b], i) => [a, b, cutWeights[i]]),
              ].filter(edge => edge[2] > 0);
              stats.weights++;
              group.weights++;

              const rightMatchings = matchings([...M, ...R], edges);
              if (rightMatchings.length < 6) return;
              const indexByEdge = new Map(
                edges.map(([a, b], i) => [edgeKey(a, b), i]),
              );
              const capacity = edges.map(edge => edge[2]);
              const matchingIndices = rightMatchings.map(
                row => row.map(edge => indexByEdge.get(edge)),
              );

              // If two rows leave a unit third matching, this cubic
              // graph is one-factorable and cannot be the active pool.
              for (let i = 0; i < matchingIndices.length; i++) {
                for (let j = 0; j <= i; j++) {
                  const remaining = capacity.slice();
                  for (const row of [matchingIndices[i], matchingIndices[j]]) {
                    for (const edge of row) remaining[edge]--;
                  }
                  if (remaining.every(weight => weight === 0 || weight === 1)) {
                    return;
                  }
                }
              }

              stats.badWeights++;
              let hasCover = false;
              let witnessKind;
              const required = capacity.map(weight => 2 * weight);
              const selected = [];

              function checkCover() {
                if (required.some(Boolean)) return;
                hasCover = true;
                separatorFree ??= tightSupport(next + 6, mother, true);
                if (!separatorFree) {
                  witnessKind = -2;
                  return;
                }

                const rightRows = selected.map(i => mateRow([
                  ...rightMatchings[i], edgeKey(L[0], L[1]), edgeKey(L[2], L[3]),
                ], next + 4));
                const isZero = rightRows.map(row => R.every(vertex => R.includes(row[vertex])));
                const zeros = isZero.filter(Boolean).length;
                if (zeros >= 2) {
                  witnessKind = zeros;
                  return;
                }

                const compatible = [];
                for (const [a, left] of leftRows.entries()) {
                  for (const [b, right] of rightRows.entries()) {
                    if (isZero[b]) continue;
                    const seen = new Set();
                    let usesBothCuts = false;
                    for (let start = 0; start < next + 4; start++) {
                      if (seen.has(start)) continue;
                      let from = start;
                      let usesLeft = false;
                      let usesRight = false;
                      do {
                        const via = left[from];
                        const to = right[via];
                        seen.add(from);
                        seen.add(via);
                        if (L.includes(from) !== L.includes(via)) usesLeft = true;
                        if (R.includes(via) !== R.includes(to)) usesRight = true;
                        from = to;
                      } while (from !== start);
                      if (usesLeft && usesRight) {
                        usesBothCuts = true;
                        break;
                      }
                    }
                    if (!usesBothCuts) compatible.push([a, b]);
                  }
                }

                // Switching the components that reach the left cut
                // makes their left row a zero and leaves an existing
                // right zero alone. Without one, use two disjoint pairs.
                const twoDisjoint = compatible.some(([a, b]) =>
                  compatible.some(([c, d]) => a !== c && b !== d),
                );
                if ((zeros === 1 && compatible.length) || (zeros === 0 && twoDisjoint)) {
                  witnessKind = zeros;
                }
              }

              function choose(start) {
                if (selected.length === 6) {
                  checkCover();
                  return;
                }
                const last = matchingIndices.length - (6 - selected.length);
                for (let i = start; i <= last; i++) {
                  const row = matchingIndices[i];
                  if (row.some(edge => required[edge] === 0)) continue;
                  for (const edge of row) required[edge]--;
                  selected.push(i);
                  choose(i + 1);
                  selected.pop();
                  for (const edge of row) required[edge]++;
                  if (witnessKind !== undefined) return;
                }
              }

              choose(0);
              if (!hasCover) return;
              stats.coverWeights++;
              group.withCover++;
              if (witnessKind === undefined) {
                group.miss++;
                stats.misses.push({
                  extra, earPairs, w, L, M, attachments: attachments.slice(),
                  pathWeights, cutWeights, weights: weights.slice(),
                });
              } else {
                stats.covered++;
                if (witnessKind === -2) group.separator++;
                else group.switchByZeroCount[witnessKind]++;
              }
            }
            assignWeights(0);
          }
        }
        attach(need, 0);
      }
    }
  }
  return stats;
}
const result = verifyMissing();
assert.equal(result.skeletons, 64);
assert.equal(result.smallValid, 5482);
assert.equal(result.weights, 42464);
assert.equal(result.badWeights, 60);
assert.equal(result.coverWeights, 60);
assert.equal(result.covered, 60);
assert.deepEqual(result.misses, []);
assert.deepEqual(result.groups, {
  '12/111': {
    weights: 18280, withCover: 32, separator: 8, switchByZeroCount: [0, 24, 0, 0], miss: 0,
  },
  '12/110': {
    weights: 7624, withCover: 4, separator: 4, switchByZeroCount: [0, 0, 0, 0], miss: 0,
  },
  '14/111': {
    weights: 10644, withCover: 20, separator: 12, switchByZeroCount: [0, 8, 0, 0], miss: 0,
  },
  '14/110': {
    weights: 5916, withCover: 4, separator: 4, switchByZeroCount: [0, 0, 0, 0], miss: 0,
  },
});
console.log(JSON.stringify(result, null, 2));
