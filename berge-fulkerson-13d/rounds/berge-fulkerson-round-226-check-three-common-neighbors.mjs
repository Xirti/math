import assert from 'node:assert/strict';

// Two unsplit vertices in a 12-vertex quartic core, with three common
// neighbors. The vertices s and t can be taken nonadjacent. A proper path
// of length at most four is covered by the separate Round225 check.
const order = 12;
const [s, t, h1, h2, h3, a, b, ...others] = [...Array(order).keys()];
const common = [h1, h2, h3];
const remaining = [a, b, ...others];
const bit = Array.from({ length: order }, (_, v) => 1 << v);
const commonMask = bit[h1] | bit[h2] | bit[h3];
const pop = new Uint8Array(1 << order);
for (let mask = 1; mask < pop.length; mask++) pop[mask] = pop[mask >> 1] + (mask & 1);

function first(mask) {
  return 31 - Math.clz32(mask & -mask);
}

function vertices(mask) {
  const result = [];
  for (; mask; mask &= mask - 1) result.push(first(mask));
  return result;
}

function addEdge(graph, u, v) {
  graph[u] |= bit[v];
  graph[v] |= bit[u];
}

function removeEdge(graph, u, v) {
  graph[u] ^= bit[v];
  graph[v] ^= bit[u];
}

function* incidenceLists(start = 0, masks = []) {
  if (masks.length === others.length) {
    yield masks;
    return;
  }
  // The five other vertices may be relabeled to order their incidence
  // masks with the common neighbors. Mask 7 would give a four-edge path.
  for (let mask = start; mask < 7; mask++) {
    yield* incidenceLists(mask, [...masks, mask]);
  }
}

function* cores() {
  const fixed = new Uint16Array(order);
  for (const v of common) {
    addEdge(fixed, s, v);
    addEdge(fixed, t, v);
  }
  addEdge(fixed, s, a);
  addEdge(fixed, t, b);

  for (const masks of incidenceLists()) {
    for (const aMask of [0, 1, 2, 4]) {
      for (const bMask of [0, 1, 2, 4]) {
        // No proper path of length three implies that the common
        // neighbors are independent and a,b have at most one common
        // neighbor as an additional neighbor.
        const incidences = [aMask, bMask, ...masks];
        if (common.some((_, i) => incidences.filter((mask) => mask & bit[i]).length !== 2)) continue;

        const graph = fixed.slice();
        for (const [i, vertex] of remaining.entries()) {
          for (const j of vertices(incidences[i])) addEdge(graph, vertex, common[j]);
        }
        const degree = remaining.map((v) => 4 - pop[graph[v]]);

        function* complete(index) {
          if (index === remaining.length) {
            yield graph;
            return;
          }
          const eligible = [];
          for (let j = index + 1; j < remaining.length; j++) {
            if (degree[j]) eligible.push(j);
          }

          function* choose(start, missing) {
            if (missing === 0) {
              yield* complete(index + 1);
              return;
            }
            for (let j = start; j <= eligible.length - missing; j++) {
              const next = eligible[j];
              degree[next]--;
              addEdge(graph, remaining[index], remaining[next]);
              yield* choose(j + 1, missing - 1);
              removeEdge(graph, remaining[index], remaining[next]);
              degree[next]++;
            }
          }
          yield* choose(0, degree[index]);
        }
        yield* complete(0);
      }
    }
  }
}

function obeysCoreCutBound(graph) {
  for (let shore = 1; shore < pop.length; shore++) {
    const size = pop[shore];
    // Simplicity and quartic degrees automatically handle sizes 2 and 3.
    if (size < 4 || size > 6 || (size === 6 && !(shore & bit[s]))) continue;
    let cut = 0;
    for (let scan = shore; scan; scan &= scan - 1) cut += pop[graph[first(scan)] & ~shore];
    if (cut < 6) return false;
  }
  return true;
}

function splitOptions(graph) {
  return Array.from(graph, (neighbors, v) => {
    if (v === s || v === t) return [];
    if (commonMask & bit[v]) return [bit[s] | bit[t]];

    const incidentCommon = neighbors & commonMask;
    if ((v === a || v === b) && incidentCommon) {
      return [(v === a ? bit[s] : bit[t]) | incidentCommon];
    }
    if (pop[incidentCommon] === 2) return [incidentCommon];

    const fixed = neighbors & -neighbors;
    return vertices(neighbors ^ fixed).map((u) => fixed | bit[u]);
  });
}

function triangles(graph) {
  const result = [];
  for (let u = 0; u < order; u++) {
    for (const v of vertices(graph[u] & ~((bit[u] << 1) - 1))) {
      for (const w of vertices(graph[u] & graph[v] & ~((bit[v] << 1) - 1))) {
        result.push([u, v, w]);
      }
    }
  }
  return result;
}

function crosses(group, u, v) {
  return Boolean(group & bit[u]) !== Boolean(group & bit[v]);
}

function triangleCanLift(triangle, groups) {
  let possibleCrosses = 0;
  for (const [i, v] of triangle.entries()) {
    if (v === s || v === t) continue;
    if (!groups[v] || crosses(groups[v], triangle[(i + 1) % 3], triangle[(i + 2) % 3])) {
      possibleCrosses++;
    }
  }
  // Zero crossings lift to a unit triangle with at most one unsplit
  // vertex, and one crossing lifts to a forbidden heavy four-cycle.
  return possibleCrosses >= 2;
}

function reaches(graph, start, destinations, blocked = 0, edgeU = -1, edgeV = -1) {
  let pending = bit[start];
  let seen = pending | blocked;
  while (pending) {
    const at = first(pending);
    pending &= pending - 1;
    let next = graph[at] & ~seen;
    if (at === edgeU) next &= ~bit[edgeV];
    if (at === edgeV) next &= ~bit[edgeU];
    if (next & destinations) return true;
    seen |= next;
    pending |= next;
  }
  return false;
}

function shortestAndSafeLength(graph, groups) {
  const path = [s];
  const residual = new Uint16Array(order);
  let shortest = 0;

  function safe(pathMask) {
    residual.set(graph);
    for (let i = 1; i < path.length; i++) removeEdge(residual, path[i - 1], path[i]);
    for (let u = 0; u < order; u++) {
      for (let scan = residual[u] & ~((bit[u] << 1) - 1); scan; scan &= scan - 1) {
        const v = first(scan);
        if (!reaches(residual, u, bit[v], 0, u, v)) return false;
      }
    }
    // The residual unit graph is bridgeless. At a seam off the path
    // each component after deleting its core vertex contains at least
    // two incident legs. Thus it suffices to test one lead component.
    for (let x = 0; x < order; x++) {
      if (pathMask & bit[x]) continue;
      const start = first(graph[x] & groups[x]);
      if (!reaches(residual, start, graph[x] & ~groups[x], bit[x])) return false;
    }
    return true;
  }

  function search(u, previous, used, limit) {
    if (u === t) {
      if (!shortest) shortest = path.length - 1;
      return path.length <= 5 || safe(used);
    }
    if (path.length > limit) return false;
    for (let scan = graph[u] & ~used; scan; scan &= scan - 1) {
      const v = first(scan);
      if (u !== s && !crosses(groups[u], previous, v)) continue;
      path.push(v);
      const succeeded = search(v, u, used | bit[v], limit);
      path.pop();
      if (succeeded) return true;
    }
    return false;
  }

  for (let limit = 2; limit < order; limit++) {
    if (search(s, -1, bit[s], limit)) return [shortest, limit];
  }
  return [shortest, 0];
}

const counts = { cores: 0, cutCores: 0, assignments: 0, shortestThree: 0, shortestFour: 0, shortestFive: 0 };
for (const graph of cores()) {
  counts.cores++;
  if (!obeysCoreCutBound(graph)) continue;
  counts.cutCores++;
  const options = splitOptions(graph);
  const split = [...common, ...remaining].sort((u, v) => options[u].length - options[v].length);
  const groups = new Uint16Array(order);
  const coreTriangles = triangles(graph);
  const byVertex = Array.from({ length: order }, (_, v) =>
    coreTriangles.filter((triangle) => triangle.includes(v)));

  function assign(index) {
    if (index === split.length) {
      counts.assignments++;
      const [shortest, safeLength] = shortestAndSafeLength(graph, groups);
      assert.ok(shortest >= 3 && shortest <= 5 && safeLength === shortest,
        JSON.stringify({ graph: [...graph], groups: [...groups], shortest, safeLength }));
      if (shortest === 3) counts.shortestThree++;
      if (shortest === 4) counts.shortestFour++;
      if (shortest === 5) counts.shortestFive++;
      return;
    }
    const v = split[index];
    for (const group of options[v]) {
      groups[v] = group;
      if (byVertex[v].every((triangle) => triangleCanLift(triangle, groups))) assign(index + 1);
    }
    groups[v] = 0;
  }
  assign(0);
}

assert.deepEqual(counts, {
  cores: 33564,
  cutCores: 33192,
  assignments: 847194,
  shortestThree: 190506,
  shortestFour: 649683,
  shortestFive: 7005,
});
console.log(counts);
