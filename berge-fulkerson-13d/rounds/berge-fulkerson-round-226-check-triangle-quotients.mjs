import assert from 'node:assert/strict';
import { pathToFileURL } from 'node:url';
import { auditQuotient } from './berge-fulkerson-round-226-check-bipartite-quotients.mjs';
import { triangleQuotients } from './berge-fulkerson-round-226-triangle-quotients.mjs';

const localPairings = [[0, 1, 2, 3], [0, 2, 1, 3], [0, 3, 1, 2]];

function splitSupport(quotient, state) {
  let order = 0;
  const copies = state.map(mask => mask ? [order++, order++] : [order++]);
  const neighbors = quotient.map(mask =>
    Array.from({ length: quotient.length }, (_, v) => v).filter(v => (mask >>> v) & 1),
  );

  function half(vertex, neighbor) {
    if (!state[vertex]) return 0;
    assert([1, 2, 4].includes(state[vertex]));
    const pairing = localPairings[31 - Math.clz32(state[vertex])];
    const position = neighbors[vertex].indexOf(neighbor);
    assert(position >= 0);
    return Math.floor(pairing.indexOf(position) / 2);
  }

  const edges = [];
  for (const [vertex, targets] of neighbors.entries()) {
    if (copies[vertex].length === 2) edges.push([...copies[vertex], 2]);
    for (const next of targets) {
      if (vertex > next) continue;
      const a = copies[vertex][half(vertex, next)];
      const b = copies[next][half(next, vertex)];
      edges.push([a, b, 1]);
    }
  }
  return { order, edges };
}

const edgeKey = (a, b) => Math.min(a, b) * 32 + Math.max(a, b);

export function hasSafeMatching(quotient, state, stats) {
  const { order, edges } = splitSupport(quotient, state);
  const adjacency = Array.from({ length: order }, () => []);
  for (const [a, b] of edges) {
    adjacency[a].push(b);
    adjacency[b].push(a);
  }

  function bridgeless(matching) {
    const used = new Set(matching.map(([a, b]) => edgeKey(a, b)));
    const support = Array(order).fill(0);
    const singles = [];
    for (const [a, b, weight] of edges) {
      const remaining = weight - Number(used.has(edgeKey(a, b)));
      if (remaining === 0) continue;
      support[a] |= 1 << b;
      support[b] |= 1 << a;
      if (remaining === 1) singles.push([a, b]);
    }

    // Only a single remaining physical edge of a given type can be a
    // bridge. Remove that type and look for a route between its endpoints.
    for (const [a, b] of singles) {
      support[a] ^= 1 << b;
      support[b] ^= 1 << a;
      let seen = 1 << a;
      let pending = seen;
      while (pending) {
        const bit = pending & -pending;
        const vertex = 31 - Math.clz32(bit);
        pending ^= bit;
        const added = support[vertex] & ~seen;
        seen |= added;
        pending |= added;
      }
      if (!((seen >>> b) & 1)) return false;
      support[a] ^= 1 << b;
      support[b] ^= 1 << a;
    }
    return true;
  }

  const matching = [];
  function choose(remaining) {
    if (!remaining) {
      stats.perfectMatchingsTested++;
      return bridgeless(matching);
    }
    const first = 31 - Math.clz32(remaining & -remaining);
    for (const neighbor of adjacency[first]) {
      if (!((remaining >>> neighbor) & 1)) continue;
      matching.push([first, neighbor]);
      if (choose(remaining ^ (1 << first) ^ (1 << neighbor))) return true;
      matching.pop();
    }
    return false;
  }
  return choose((1 << order) - 1);
}

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
  const { representatives } = triangleQuotients();
  const report = {
    quotients: 0, conditional: 0, nodes: 0,
    minHamilton: Infinity, maxHamilton: 0, fallback: 0, perfectMatchingsTested: 0,
  };
  const fallbackQuotients = new Set();

  for (const [index, quotient] of representatives.entries()) {
    const stats = auditQuotient(quotient, [index], true, state => {
      report.fallback++;
      fallbackQuotients.add(index);
      const safe = hasSafeMatching(quotient, state, report);
      assert(safe, JSON.stringify({ index, quotient, state }));
      // Returning from this hook continues CSP search. It does not
      // certify another full assignment for the same unsplit mask.
    });
    report.quotients++;
    report.conditional += stats.conditional;
    report.nodes += stats.nodes;
    report.minHamilton = Math.min(report.minHamilton, stats.hamilton);
    report.maxHamilton = Math.max(report.maxHamilton, stats.hamilton);
  }
  assert.deepEqual(report, {
    quotients: 1342, conditional: 1003884, nodes: 1015750,
    minHamilton: 82, maxHamilton: 212, fallback: 26, perfectMatchingsTested: 26,
  });
  assert.deepEqual(Array.from(fallbackQuotients), [409, 534, 1174]);
  console.log(JSON.stringify({ ...report, fallbackQuotients: Array.from(fallbackQuotients) }, null, 2));
}
