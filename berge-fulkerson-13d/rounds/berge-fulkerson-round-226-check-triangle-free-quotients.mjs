import assert from 'node:assert/strict';
import { pathToFileURL } from 'node:url';
import { auditQuotient } from './berge-fulkerson-round-226-check-bipartite-quotients.mjs';

// A shortest odd cycle in a triangle-free nonbipartite four-regular
// quotient of order 12 has length 5. For a longer shortest odd cycle,
// its outside neighbors meet it in at most two places: every pair of
// neighbors must have circular distance two, and three such points
// cannot be pairwise at distance two. Counting the edges out of the
// cycle would give 2m <= 2(12-m), which contradicts m >= 7.

const order = 12;
const cycleOrder = 5;
const full = (1 << order) - 1;
const profiles = [
  0,
  ...Array.from({ length: cycleOrder }, (_, i) => 1 << i),
  ...Array.from({ length: cycleOrder }, (_, i) =>
    (1 << i) | (1 << ((i + 2) % cycleOrder)),
  ),
].sort((a, b) => a - b);

function population(mask) {
  let count = 0;
  for (; mask; mask &= mask - 1) count++;
  return count;
}

function hasWidthSix(adjacency) {
  let width = 0;
  let mask = 0;
  let size = 0;
  for (let i = 1; i < (1 << (order - 1)); i++) {
    const bit = i & -i;
    const vertex = 31 - Math.clz32(bit);
    const sign = (mask & bit) ? -1 : 1;
    width += sign * (4 - 2 * population(adjacency[vertex] & mask));
    size += sign;
    mask ^= bit;
    if (size >= 2 && size <= order - 2 && width < 6) return false;
  }
  return true;
}

// Normalize over every ordered five-cycle. For each such cycle, sort
// the outside neighbor profiles and permute labels inside the equal
// profile groups. This enumerates the same code set for isomorphic
// triangle-free graphs, and identical codes define identical graphs.
function canonical(adjacency) {
  let best;
  const path = [];

  function normalize(outsideMask) {
    const groups = new Map();
    for (let u = 0; u < order; u++) {
      if (!((outsideMask >>> u) & 1)) continue;
      let profile = 0;
      for (const [position, v] of path.entries()) {
        if ((adjacency[u] >>> v) & 1) profile |= 1 << position;
      }
      if (!groups.has(profile)) groups.set(profile, []);
      groups.get(profile).push(u);
    }
    const cells = Array.from(groups).sort(([a], [b]) => a - b).map(([, list]) => list);

    function labelOutside(cell, sequence) {
      if (cell === cells.length) {
        const numbering = [...path, ...sequence];
        let code = '';
        for (let i = 1; i < order; i++) {
          for (let j = 0; j < i; j++) {
            code += (adjacency[numbering[i]] >>> numbering[j]) & 1;
          }
        }
        if (best === undefined || code < best) best = code;
        return;
      }
      const list = cells[cell];
      function permute(remaining, choice) {
        if (!remaining.length) {
          labelOutside(cell + 1, [...sequence, ...choice]);
          return;
        }
        for (const [i, vertex] of remaining.entries()) {
          const rest = remaining.filter((_, j) => i !== j);
          permute(rest, [...choice, vertex]);
        }
      }
      permute(list, []);
    }
    labelOutside(0, []);
  }

  function visit(start, last, remaining) {
    if (path.length === cycleOrder) {
      if ((adjacency[last] >>> start) & 1) normalize(remaining);
      return;
    }
    for (let options = adjacency[last] & remaining; options; options &= options - 1) {
      const bit = options & -options;
      const vertex = 31 - Math.clz32(bit);
      path.push(vertex);
      visit(start, vertex, remaining ^ bit);
      path.pop();
    }
  }

  for (let start = 0; start < order; start++) {
    path.push(start);
    visit(start, start, full ^ (1 << start));
    path.pop();
  }
  assert(best !== undefined);
  return best;
}

const selectedProfiles = [];
const cycleDegrees = Array(cycleOrder).fill(0);
const counters = { profiles: 0, labelled: 0, cyclicSix: 0 };
const representatives = new Map();

function completeOutsideGraph() {
  counters.profiles++;
  const adjacency = Array(order).fill(0);
  const unmet = Array(order).fill(0);
  function add(a, b) {
    adjacency[a] |= 1 << b;
    adjacency[b] |= 1 << a;
  }
  function remove(a, b) {
    adjacency[a] ^= 1 << b;
    adjacency[b] ^= 1 << a;
  }

  for (let a = 0; a < cycleOrder; a++) add(a, (a + 1) % cycleOrder);
  for (let a = cycleOrder; a < order; a++) {
    const profile = selectedProfiles[a - cycleOrder];
    for (let b = 0; b < cycleOrder; b++) {
      if ((profile >>> b) & 1) add(a, b);
    }
    unmet[a] = 4 - population(profile);
  }

  function complete(first) {
    while (first < order && !unmet[first]) first++;
    if (first === order) {
      counters.labelled++;
      if (!hasWidthSix(adjacency)) return;
      counters.cyclicSix++;
      const code = canonical(adjacency);
      if (!representatives.has(code)) representatives.set(code, adjacency.slice());
      return;
    }

    const possible = [];
    for (let b = first + 1; b < order; b++) {
      if (unmet[b] && !(adjacency[first] & adjacency[b])) possible.push(b);
    }

    function choose(start, left) {
      if (!left) {
        complete(first + 1);
        return;
      }
      for (let i = start; i <= possible.length - left; i++) {
        const b = possible[i];
        if (adjacency[first] & adjacency[b]) continue;
        add(first, b);
        unmet[first]--;
        unmet[b]--;
        choose(i + 1, left - 1);
        unmet[first]++;
        unmet[b]++;
        remove(first, b);
      }
    }
    choose(0, unmet[first]);
  }
  complete(cycleOrder);
}

function chooseProfiles(start) {
  if (selectedProfiles.length === order - cycleOrder) {
    if (cycleDegrees.every(degree => degree === 2)) completeOutsideGraph();
    return;
  }
  for (let i = start; i < profiles.length; i++) {
    const mask = profiles[i];
    for (let v = 0; v < cycleOrder; v++) cycleDegrees[v] += (mask >>> v) & 1;
    if (cycleDegrees.every(degree => degree <= 2)) {
      selectedProfiles.push(mask);
      chooseProfiles(i);
      selectedProfiles.pop();
    }
    for (let v = 0; v < cycleOrder; v++) cycleDegrees[v] -= (mask >>> v) & 1;
  }
}
chooseProfiles(0);

assert.deepEqual(counters, { profiles: 36, labelled: 455, cyclicSix: 455 });
assert.equal(representatives.size, 8);
export function triangleFreeNonbipartiteQuotients() {
  return Array.from(representatives)
    .sort(([a], [b]) => a.localeCompare(b))
    .map(([, adjacency]) => adjacency);
}

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
  const result = triangleFreeNonbipartiteQuotients().map(
    (adjacency, i) => auditQuotient(adjacency, [i + 1]),
  );
  assert.deepEqual(result, [
    { parts: [1], hamilton: 185, unconditional: 1287, conditional: 760, nodes: 2356 },
    { parts: [2], hamilton: 203, unconditional: 1147, conditional: 900, nodes: 2073 },
    { parts: [3], hamilton: 200, unconditional: 1167, conditional: 880, nodes: 2170 },
    { parts: [4], hamilton: 192, unconditional: 1211, conditional: 836, nodes: 1880 },
    { parts: [5], hamilton: 142, unconditional: 1315, conditional: 732, nodes: 2052 },
    { parts: [6], hamilton: 240, unconditional: 1096, conditional: 951, nodes: 4155 },
    { parts: [7], hamilton: 184, unconditional: 1115, conditional: 932, nodes: 3020 },
    { parts: [8], hamilton: 212, unconditional: 1108, conditional: 939, nodes: 2370 },
  ]);
  console.log(JSON.stringify({ counters, result }, null, 2));
}
