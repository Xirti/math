import assert from 'node:assert/strict';
import { pathToFileURL } from 'node:url';

// A 12-vertex quartic core with two nonadjacent unsplit vertices s,t and
// exactly two common neighbors. Check every assignment for which the
// shortest proper s,t-path is longer than four. Round225 covers the
// cases admitting a path of length at most four.
const order = 12;
const [s, t, h1, h2, a1, a2, b1, b2, ...others] = [...Array(order).keys()];
const common = [h1, h2];
const left = [a1, a2];
const right = [b1, b2];
const remaining = [...left, ...right, ...others];
const bit = Array.from({ length: order }, (_, v) => 1 << v);
const commonMask = bit[h1] | bit[h2];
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



function* incidenceLists(length, maximum, start = 0, masks = []) {
  if (masks.length === length) {
    yield masks;
    return;
  }
  for (let mask = start; mask <= maximum; mask++) {
    yield* incidenceLists(length, maximum, mask, [...masks, mask]);
  }
}

function* cores() {
  const fixed = new Uint16Array(order);
  for (const v of common) {
    addEdge(fixed, s, v);
    addEdge(fixed, t, v);
  }
  for (const v of left) addEdge(fixed, s, v);
  for (const v of right) addEdge(fixed, t, v);

  // Absence of a proper 2-path pairs the high ports at each common
  // neighbor. Absence of a proper 3-path forbids their mutual edge,
  // and limits each exclusive neighbor to at most one common port.
  // Within each of these three families, relabel freely to order masks.
  const exclusive = [...incidenceLists(2, 2)];
  for (const shared of incidenceLists(4, 3)) {
    for (const sMasks of exclusive) {
      for (const tMasks of exclusive) {
        const incidences = [...sMasks, ...tMasks, ...shared];
        if (common.some((_, i) => incidences.filter((mask) => mask & bit[i]).length !== 2)) continue;

        const graph = fixed.slice();
        for (const [i, v] of remaining.entries()) {
          for (const j of vertices(incidences[i])) addEdge(graph, v, common[j]);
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
    if (v < others[0] && incidentCommon) {
      return [(left.includes(v) ? bit[s] : bit[t]) | incidentCommon];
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

function hasSafePath(graph, groups, maxLength) {
  const path = [s];
  const residual = new Uint16Array(order);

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

  function search(u, previous, used) {
    if (u === t) return safe(used);
    if (path.length > maxLength) return false;
    for (let scan = graph[u] & ~used; scan; scan &= scan - 1) {
      const v = first(scan);
      if (u !== s && !crosses(groups[u], previous, v)) continue;
      path.push(v);
      const succeeded = search(v, u, used | bit[v]);
      path.pop();
      if (succeeded) return true;
    }
    return false;
  }

  return search(s, -1, bit[s]);
}



function shortPaths(graph) {
  const result = [];
  const path = [s];
  function search(u, used) {
    if (u === t) {
      result.push(path.slice(1, -1).map((v, i) => [v, path[i], path[i + 2]]));
      return;
    }
    if (path.length === 5) return;
    for (let scan = graph[u] & ~used; scan; scan &= scan - 1) {
      const v = first(scan);
      path.push(v);
      search(v, used | bit[v]);
      path.pop();
    }
  }
  search(s, bit[s]);
  return result;
}

function visitLongAssignments(graph, options, visit) {
  const paths = shortPaths(graph);
  const pathCount = new Uint8Array(order);
  for (const path of paths) {
    for (const [v] of path) pathCount[v]++;
  }
  const split = options.flatMap((choices, v) => choices.length ? [v] : []).sort((u, v) =>
    options[u].length - options[v].length || pathCount[v] - pathCount[u]);
  const position = new Uint8Array(order);
  split.forEach((v, i) => { position[v] = i; });

  // A branch is removed if all ports of a proper short path have been
  // fixed, or if a core triangle can no longer lift legally.
  const becomesComplete = Array.from({ length: order }, () => []);
  for (const path of paths) {
    const last = Math.max(...path.map(([v]) => position[v]));
    becomesComplete[split[last]].push(path);
  }
  const coreTriangles = triangles(graph);
  const byVertex = Array.from({ length: order }, (_, v) =>
    coreTriangles.filter((triangle) => triangle.includes(v)));
  const groups = new Uint16Array(order);

  function assign(index) {
    if (index === split.length) {
      visit(groups);
      return;
    }
    const v = split[index];
    for (const group of options[v]) {
      groups[v] = group;
      const short = becomesComplete[v].some((path) =>
        path.every(([u, before, after]) => crosses(groups[u], before, after)));
      if (!short && byVertex[v].every((triangle) => triangleCanLift(triangle, groups))) {
        assign(index + 1);
      }
    }
    groups[v] = 0;
  }
  assign(0);
}

export { addEdge, bit, hasSafePath, obeysCoreCutBound, pop, removeEdge, vertices, visitLongAssignments };

if (process.argv[1] && pathToFileURL(process.argv[1]).href === import.meta.url) {
  const counts = { cores: 0, cutCores: 0, longAssignments: 0, safeFive: 0 };
  for (const graph of cores()) {
    counts.cores++;
    if (!obeysCoreCutBound(graph)) continue;
    counts.cutCores++;
    visitLongAssignments(graph, splitOptions(graph), (groups) => {
      counts.longAssignments++;
      assert.ok(hasSafePath(graph, groups, 5), JSON.stringify({ graph: [...graph], groups: [...groups] }));
      counts.safeFive++;
    });
  }
  assert.deepEqual(counts, { cores: 239129, cutCores: 226186, longAssignments: 6404, safeFive: 6404 });
  console.log(counts);
}
