'use strict';

// Exact finite check for the seven/nine exposed cut in Round 89.
// Edges are [endpoint, endpoint, multiplicity], with zero-based endpoints.
const labelMask = (1 << 7) - 1;
const allVertices = (1 << 16) - 1;
const shoreLimit = 1 << 15;
const bitCount = new Uint8Array(allVertices + 1);
for (let mask = 1; mask <= allVertices; mask++) {
  bitCount[mask] = 1 + bitCount[mask & (mask - 1)];
}

function firstVertex(mask) {
  return 31 - Math.clz32(mask & -mask);
}

function* subsetsOfSize(mask, size) {
  for (let subset = mask; ; subset = (subset - 1) & mask) {
    if (bitCount[subset] === size) yield subset;
    if (subset === 0) return;
  }
}

function visitPairings(mask, visit, edges = []) {
  if (mask === 0) {
    visit(edges);
    return;
  }
  const u = firstVertex(mask);
  const rest = mask ^ (1 << u);
  for (let choices = rest; choices; choices &= choices - 1) {
    const v = firstVertex(choices);
    edges.push([u, v, 2]);
    visitPairings(rest ^ (1 << v), visit, edges);
    edges.pop();
  }
}

function crosses(shore, u, v) {
  return ((shore >>> u) ^ (shore >>> v)) & 1;
}

function visitShoreGraphs(contacts, cutHeavyEndpoint, terminals, canonicalPairs, visit) {
  const n = contacts.length;
  const longShore = n === 9;
  const vertices = (1 << n) - 1;
  const heavyOutside = cutHeavyEndpoint < 0 ? 0 : 1 << cutHeavyEndpoint;
  if (terminals & heavyOutside) return;
  const needHeavy = vertices ^ terminals ^ heavyOutside;
  if (bitCount[needHeavy] % 2 !== 0) return;
  const pairedVertices = Array.from({ length: n }, (_, i) => i)
    .filter(i => needHeavy & (1 << i));

  visitPairings(needHeavy, heavy => {
    if (canonicalPairs && heavy.some(([u, v], i) =>
      u !== pairedVertices[2 * i] || v !== pairedVertices[2 * i + 1])) return;

    const remaining = contacts.map((contact, i) =>
      4 - contact - ((needHeavy >>> i) & 1) * 2);
    if (remaining.some(degree => degree < 0)) return;
    const adjacent = Array(n).fill(0);
    const heavyPartner = Array(n).fill(-1);
    const edges = heavy.slice();
    for (const [u, v] of heavy) {
      adjacent[u] |= 1 << v;
      adjacent[v] |= 1 << u;
      heavyPartner[u] = v;
      heavyPartner[v] = u;
    }

    // A new light edge cannot repeat an edge or close a triangle or square
    // whose other edges already include a heavy edge.
    function canAdd(u, v) {
      if (adjacent[u] & (1 << v)) return false;
      const p = heavyPartner[u];
      const q = heavyPartner[v];
      if (p >= 0 && (adjacent[p] & ((1 << v) | adjacent[v]))) return false;
      if (q >= 0 && (adjacent[q] & ((1 << u) | adjacent[u]))) return false;
      for (let mask = adjacent[u]; mask; mask &= mask - 1) {
        const middle = heavyPartner[firstVertex(mask)];
        if (middle >= 0 && (adjacent[v] & (1 << middle))) return false;
      }
      return true;
    }

    function add(u, v) {
      adjacent[u] |= 1 << v;
      adjacent[v] |= 1 << u;
      remaining[u]--;
      remaining[v]--;
      edges.push([u, v, 1]);
    }

    function remove(u, v) {
      adjacent[u] ^= 1 << v;
      adjacent[v] ^= 1 << u;
      remaining[u]++;
      remaining[v]++;
      edges.pop();
    }

    if (longShore && !(adjacent[7] & (1 << 8))) {
      if (remaining[7] === 0 || remaining[8] === 0 || !canAdd(7, 8)) return;
      add(7, 8);
    }

    function complete(vertex) {
      while (vertex < n && remaining[vertex] === 0) vertex++;
      if (vertex === n) {
        for (let shore = 1; shore <= vertices; shore++) {
          const size = bitCount[shore];
          if (size < 3 || size % 2 === 0) continue;
          const matchingCrossings = size - (longShore && (shore & 384) === 384 ? 2 : 0);
          let capacity = 4 * size;
          for (const [u, v, weight] of edges) {
            if ((shore & (1 << u)) && (shore & (1 << v))) capacity -= 2 * weight;
          }
          if (capacity < 6 || 3 * (capacity - 4) < 2 * (matchingCrossings - 1)) return;
        }
        visit(edges);
        return;
      }

      let available = 0;
      for (let other = vertex + 1; other < n; other++) {
        if (remaining[other] > 0 && canAdd(vertex, other)) available |= 1 << other;
      }
      for (const neighbours of subsetsOfSize(available, remaining[vertex])) {
        let added = 0;
        for (let mask = neighbours; mask; mask &= mask - 1) {
          const other = firstVertex(mask);
          if (!canAdd(vertex, other)) break;
          add(vertex, other);
          added |= 1 << other;
        }
        if (added === neighbours) complete(vertex + 1);
        // Edges are added in increasing order and removed in reverse order.
        while (added) {
          const other = 31 - Math.clz32(added);
          remove(vertex, other);
          added ^= 1 << other;
        }
      }
    }

    complete(0);
  });
}

const fourSets = [...subsetsOfSize(labelMask, 4)];
const fourSetIndex = new Map(fourSets.map((mask, index) => [mask, BigInt(index)]));

function matchableFourSets(edges, forcedOutside = -1) {
  let result = 0n;
  for (let i = 0; i < edges.length; i++) {
    const [u, v] = edges[i];
    if (u >= 7 || v >= 7 || u === forcedOutside || v === forcedOutside) continue;
    const first = (1 << u) | (1 << v);
    for (let j = i + 1; j < edges.length; j++) {
      const [w, z] = edges[j];
      if (w >= 7 || z >= 7 || w === forcedOutside || z === forcedOutside) continue;
      const second = (1 << w) | (1 << z);
      if ((first & second) === 0) result |= 1n << fourSetIndex.get(first | second);
    }
  }
  return result;
}

const fixedMatching = Array.from({ length: 7 }, (_, i) => [i, i + 7]).concat([[14, 15]]);
const fixedCrossings = new Uint8Array(shoreLimit);
for (let shore = 1; shore < shoreLimit; shore++) {
  fixedCrossings[shore] = fixedMatching.reduce((sum, [u, v]) => sum + crosses(shore, u, v), 0);
}
const internalWeight = new Uint8Array(shoreLimit);

function globalDangerousCuts(edges) {
  const light = new Uint16Array(16);
  const heavy = new Uint16Array(16);
  for (const [u, v, weight] of edges) {
    const adjacency = weight === 1 ? light : heavy;
    adjacency[u] |= 1 << v;
    adjacency[v] |= 1 << u;
  }
  for (const [u, v, weight] of edges) {
    if (weight !== 2) continue;
    const atU = (light[u] | heavy[u]) ^ (1 << v);
    const atV = (light[v] | heavy[v]) ^ (1 << u);
    if (atU & atV) return null;
    for (let mask = atU; mask; mask &= mask - 1) {
      const middle = firstVertex(mask);
      if ((light[middle] | heavy[middle]) & atV) return null;
    }
  }
  const dangerous = [];
  for (let shore = 1; shore < shoreLimit; shore++) {
    const u = firstVertex(shore);
    const rest = shore ^ (1 << u);
    internalWeight[shore] = internalWeight[rest] +
      bitCount[light[u] & rest] + 2 * bitCount[heavy[u] & rest];
    const size = bitCount[shore];
    if (size < 3 || size > 13 || size % 2 === 0) continue;
    const capacity = 4 * size - 2 * internalWeight[shore];
    if (capacity < 6 || 3 * (capacity - 4) < 2 * (fixedCrossings[shore] - 1)) return null;
    if (capacity > 8) continue;
    let cutEdges = 0;
    edges.forEach(([v, w], index) => {
      cutEdges |= crosses(shore, v, w) << index;
    });
    dangerous.push([cutEdges, capacity - 3]);
  }
  return dangerous;
}

function hasSafeMatching(edges, dangerous) {
  const incident = Array.from({ length: 16 }, () => []);
  edges.forEach(([u, v], i) => {
    incident[u].push([v, i]);
    incident[v].push([u, i]);
  });
  function complete(vertices, chosen) {
    if (vertices === 0) {
      return dangerous.every(([mask, maximum]) => countEdgeBits(mask & chosen) <= maximum);
    }
    const u = firstVertex(vertices);
    return incident[u].some(([v, i]) =>
      (vertices & (1 << v)) &&
      complete(vertices ^ (1 << u) ^ (1 << v), chosen | (1 << i)));
  }
  return complete(allVertices, 0);
}

function countEdgeBits(mask) {
  return bitCount[mask & allVertices] + bitCount[mask >>> 16];
}

function smallShores(doublePort) {
  const graphs = [];
  for (let count = 0; count <= 4; count++) {
    for (const zeroTerminal of [0, 1]) {
      if (zeroTerminal && (doublePort || count === 0)) continue;
      let terminals = zeroTerminal;
      for (let i = 0; i < count - zeroTerminal; i++) terminals |= 1 << (6 - i);
      visitShoreGraphs([2, 1, 1, 1, 1, 1, 1], doublePort ? 0 : -1, terminals, true, edges => {
        graphs.push({ count, edges: edges.slice(), compatible: matchableFourSets(edges) });
      });
    }
  }
  return graphs;
}

function checkType(doublePort, extraAt) {
  const candidates = smallShores(doublePort);
  const stats = { paired: 0, splice: 0, discarded: 0, safe: 0 };
  const contacts = [1, 1, 1, 1, 1, 1, 1, 0, 0];
  contacts[extraAt]++;
  for (let count = 0; count <= 4; count++) {
    const small = candidates.filter(graph => graph.count === 4 - count);
    if (small.length === 0) continue;
    for (const terminals of subsetsOfSize(511, count)) {
      visitShoreGraphs(contacts, doublePort ? 0 : -1, terminals, false, large => {
        const critical = large.find(([u, v, weight]) =>
          weight === 2 && (u < 7) !== (v < 7) && contacts[u] + contacts[v] === 2);
        const forcedOutside = critical ? Math.min(critical[0], critical[1]) : -1;
        const compatible = matchableFourSets(large, forcedOutside);
        for (const graph of small) {
          stats.paired++;
          if (graph.compatible & compatible) {
            stats.splice++;
            continue;
          }
          const edges = graph.edges.concat(large.map(([u, v, weight]) => [u + 7, v + 7, weight]));
          for (let label = 0; label < 7; label++) {
            edges.push([label, label + 7, doublePort && label === 0 ? 2 : 1]);
          }
          if (!doublePort) edges.push([0, extraAt + 7, 1]);
          const dangerous = globalDangerousCuts(edges);
          if (dangerous === null) {
            stats.discarded++;
            continue;
          }
          if (!hasSafeMatching(edges, dangerous)) {
            throw new Error(JSON.stringify({ doublePort, extraAt, edges }));
          }
          stats.safe++;
        }
      });
    }
  }
  console.log(JSON.stringify({ doublePort, extraAt, ...stats }));
}

checkType(true, 0);
for (let extraAt = 1; extraAt <= 7; extraAt++) checkType(false, extraAt);
