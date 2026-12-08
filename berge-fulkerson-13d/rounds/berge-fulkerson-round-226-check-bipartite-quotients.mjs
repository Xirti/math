import assert from 'node:assert/strict';
import { pathToFileURL } from 'node:url';

// A twelve-vertex simple bipartite four-regular graph is K_{6,6}
// minus an even two-factor. The following four lists give the deleted
// cycle half-lengths, and are exhaustive up to side-preserving relabeling.
const deletedHalfLengths = [[2, 2, 2], [2, 4], [3, 3], [6]];
const order = 12;
const sideSize = 6;
const full = (1 << order) - 1;
const localPairings = [[0, 1, 2, 3], [0, 2, 1, 3], [0, 3, 1, 2]];

function population(mask) {
  let count = 0;
  for (; mask; mask &= mask - 1) count++;
  return count;
}

function quotient(halfLengths) {
  const left = (1 << sideSize) - 1;
  const adjacency = Array.from({ length: order }, (_, vertex) =>
    vertex < sideSize ? full ^ left : left,
  );
  let offset = 0;
  for (const length of halfLengths) {
    for (let i = 0; i < length; i++) {
      const a = offset + i;
      for (const b of [offset + i + sideSize, offset + (i + 1) % length + sideSize]) {
        adjacency[a] ^= 1 << b;
        adjacency[b] ^= 1 << a;
      }
    }
    offset += length;
  }
  assert.equal(offset, sideSize);
  assert(adjacency.every(mask => population(mask) === 4));
  return adjacency;
}

function sameHalfMask(neighbors, a, b) {
  const first = neighbors.indexOf(a);
  const second = neighbors.indexOf(b);
  const block = localPairings.findIndex(pairing =>
    (pairing.indexOf(first) < 2) === (pairing.indexOf(second) < 2),
  );
  assert(first >= 0 && second >= 0 && block >= 0);
  return 1 << block;
}

function labeledTriangles(adjacency) {
  const neighbors = adjacency.map(mask =>
    Array.from({ length: order }, (_, vertex) => vertex).filter(v => (mask >>> v) & 1),
  );
  const triangles = [];
  for (let a = 0; a < order; a++) {
    for (let b = 0; b < a; b++) {
      if (!((adjacency[a] >>> b) & 1)) continue;
      for (let c = 0; c < b; c++) {
        if (((adjacency[a] & adjacency[b]) >>> c) & 1) {
          triangles.push([
            [a, sameHalfMask(neighbors[a], b, c)],
            [b, sameHalfMask(neighbors[b], c, a)],
            [c, sameHalfMask(neighbors[c], a, b)],
          ]);
        }
      }
    }
  }
  return triangles;
}

function hamiltonComplements(adjacency) {
  const neighbors = adjacency.map(mask =>
    Array.from({ length: order }, (_, vertex) => vertex).filter(v => (mask >>> v) & 1),
  );
  const path = [0];
  const complements = [];

  function record() {
    const remainingEdges = adjacency.slice();
    for (let i = 0; i < order; i++) {
      const a = path[i];
      const b = path[(i + 1) % order];
      remainingEdges[a] ^= 1 << b;
      remainingEdges[b] ^= 1 << a;
    }
    const remainingNeighbors = remainingEdges.map((mask, vertex) =>
      neighbors[vertex].filter(v => (mask >>> v) & 1),
    );
    assert(remainingNeighbors.every(list => list.length === 2));

    // A vertex has exactly one split assignment making its two
    // complementary edges land in the same half.
    const blocking = remainingNeighbors.map(([a, b], vertex) =>
      sameHalfMask(neighbors[vertex], a, b),
    );

    const cycles = [];
    let unseen = full;
    while (unseen) {
      let vertex = 31 - Math.clz32(unseen & -unseen);
      let previous = -1;
      const cycle = [];
      while ((unseen >>> vertex) & 1) {
        cycle.push(vertex);
        unseen ^= 1 << vertex;
        const [a, b] = remainingNeighbors[vertex];
        const next = a === previous ? b : a;
        previous = vertex;
        vertex = next;
      }
      assert.equal(vertex, cycle[0]);
      cycles.push(cycle);
    }
    complements.push({ blocking, cycles });
  }

  function visit(last, remaining) {
    if (!remaining) {
      if ((adjacency[last] & 1) && path[1] < last) record();
      return;
    }
    for (let options = adjacency[last] & remaining; options; options &= options - 1) {
      const bit = options & -options;
      const vertex = 31 - Math.clz32(bit);
      path.push(vertex);
      visit(vertex, remaining ^ bit);
      path.pop();
    }
  }
  visit(0, full ^ 1);
  return complements;
}

// For fixed unsplit vertices, a Hamiltonian complement that has a cycle
// with odd unsplit count is unusable before considering split assignments.
// Each remaining row lists pairs of blocked vertices that can invalidate
// that complement. The pair must lie on one cycle and its vertices must
// have opposite prefix parity in the unsplit vertices.
function failureClauses(complements, unsplit) {
  const clauses = [];
  for (const { blocking, cycles } of complements) {
    const pairs = [];
    let even = true;
    for (const cycle of cycles) {
      const groups = [[], []];
      let parity = 0;
      for (const vertex of cycle) {
        if ((unsplit >>> vertex) & 1) parity ^= 1;
        else groups[parity].push(vertex);
      }
      if (parity) {
        even = false;
        break;
      }
      for (const a of groups[0]) {
        for (const b of groups[1]) pairs.push([a, blocking[a], b, blocking[b]]);
      }
    }
    if (!even) continue;
    if (!pairs.length) return null; // This Hamilton cycle works for all split assignments.
    clauses.push(pairs);
  }
  return clauses;
}

// Find a split assignment forcing at least one bad pair per row.
// Domain masks 1,2,4 denote the three local pairings. Branching exhausts
// the current domain, and forcing a unique feasible pair is equivalent
// to satisfying that disjunction in the current domains.
function findCounterexample(clauses, unsplit, stats, triangles, certifyAlternative) {
  const initial = Array.from({ length: order }, (_, i) =>
    (unsplit >>> i) & 1 ? 0 : 7,
  );
  const allSplit = [];
  for (const triangle of triangles) {
    const split = triangle.filter(([vertex]) => !((unsplit >>> vertex) & 1));
    if (split.length === 3) {
      allSplit.push(split);
      continue;
    }
    // A triangle with one split cannot cross its seam (it would give
    // a forbidden four-cycle); with two splits it must cross both seams
    // (zero crossings leave an undersized three-point cut, one a four-cycle).
    for (const [vertex, sameHalf] of split) {
      initial[vertex] &= split.length === 1 ? sameHalf : 7 ^ sameHalf;
      if (!initial[vertex]) return;
    }
  }
  const fixed = (state, [a, x, b, y]) => state[a] === x && state[b] === y;
  const allowed = (state, [a, x, b, y]) => (state[a] & x) && (state[b] & y);

  function search(state) {
    stats.nodes++;
    let changed;
    do {
      changed = false;
      for (const triangle of allSplit) {
        // Three split corners allow at most one turn within a half.
        const forced = triangle.filter(([vertex, sameHalf]) => state[vertex] === sameHalf);
        if (forced.length > 1) return;
        if (!forced.length) continue;
        for (const [vertex, sameHalf] of triangle) {
          if (vertex === forced[0][0] || !(state[vertex] & sameHalf)) continue;
          state[vertex] ^= sameHalf;
          if (!state[vertex]) return;
          changed = true;
        }
      }
      for (const row of clauses) {
        if (row.some(pair => fixed(state, pair))) continue;
        const possible = row.filter(pair => allowed(state, pair));
        if (!possible.length) return;
        if (possible.length === 1) {
          const [a, x, b, y] = possible[0];
          state[a] = x;
          state[b] = y;
          changed = true;
        }
      }
    } while (changed);

    const votes = Array(order).fill(0);
    for (const row of clauses) {
      if (row.some(pair => fixed(state, pair))) continue;
      for (const pair of row) {
        if (allowed(state, pair)) {
          votes[pair[0]]++;
          votes[pair[2]]++;
        }
      }
    }

    let branch = -1;
    let rank = -1;
    for (let i = 0; i < order; i++) {
      if (population(state[i]) > 1 && votes[i] > rank) {
        branch = i;
        rank = votes[i];
      }
    }
    if (branch < 0) {
      assert(clauses.every(row => row.some(pair => fixed(state, pair))));
      if (certifyAlternative) {
        certifyAlternative(state);
        return;
      }
      return state;
    }
    for (const bit of [1, 2, 4]) {
      if (!(state[branch] & bit)) continue;
      const next = state.slice();
      next[branch] = bit;
      const witness = search(next);
      if (witness) return witness;
    }
  }
  return search(initial);
}

export function auditQuotient(
  adjacency, parts, requireTriangleCompatibility = false, certifyAlternative,
) {
  const complements = hamiltonComplements(adjacency);
  const triangles = requireTriangleCompatibility ? labeledTriangles(adjacency) : [];
  const stats = {
    parts, hamilton: complements.length, unconditional: 0, conditional: 0, nodes: 0,
  };
  for (let unsplit = 0; unsplit < full; unsplit++) {
    if (population(unsplit) % 2) continue;
    const clauses = failureClauses(complements, unsplit);
    if (!clauses) {
      stats.unconditional++;
      continue;
    }
    stats.conditional++;
    const witness = findCounterexample(
      clauses, unsplit, stats, triangles, certifyAlternative,
    );
    assert.equal(witness, undefined, JSON.stringify({ parts, unsplit, witness }));
  }
  assert.equal(stats.unconditional + stats.conditional, 2047);
  return stats;
}

export function bipartiteQuotients() {
  return deletedHalfLengths.map(quotient);
}

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
  const result = bipartiteQuotients().map(
    (adjacency, index) => auditQuotient(adjacency, deletedHalfLengths[index]),
  );
  assert.deepEqual(result, [
    { parts: [2, 2, 2], hamilton: 352, unconditional: 812, conditional: 1235, nodes: 11681 },
    { parts: [2, 4], hamilton: 336, unconditional: 846, conditional: 1201, nodes: 3337 },
    { parts: [3, 3], hamilton: 300, unconditional: 861, conditional: 1186, nodes: 2422 },
    { parts: [6], hamilton: 335, unconditional: 863, conditional: 1184, nodes: 2126 },
  ]);
  console.log(JSON.stringify(result, null, 2));
}
