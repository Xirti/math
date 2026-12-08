import assert from 'node:assert/strict';
import {
  addEdge, bit, hasSafePath, obeysCoreCutBound, pop, removeEdge, vertices, visitLongAssignments,
} from './berge-fulkerson-round-226-check-two-common-neighbors.mjs';

// Cases with zero or one common neighbor. The two nonadjacent unsplit
// vertices retain the shared module's labels 0 and 1. Enumerate their
// core graph by prescribing the neighbors of the 2 or 3 outer vertices.
const order = 12;
const [s, t, ...split] = [...Array(order).keys()];

function* familyIncidences(family, outer, graph) {
  const masks = [];
  const degrees = Array(outer.length).fill(0);

  function* assign(index, minimum) {
    if (index === family.length) {
      yield { masks: [...masks], degrees: [...degrees] };
      return;
    }
    const v = family[index];
    if (index > 0 && pop[graph[v]] !== pop[graph[family[index - 1]]]) minimum = 0;
    for (let mask = minimum; mask < 1 << outer.length; mask++) {
      if (pop[graph[v]] + pop[mask] > 4) continue;
      const neighbors = vertices(mask);
      masks.push(mask);
      for (const u of neighbors) degrees[u]++;
      yield* assign(index + 1, mask);
      for (const u of neighbors) degrees[u]--;
      masks.pop();
    }
  }
  yield* assign(0, 0);
}

function* finishExclusiveEdges(graph, exclusive) {
  const degree = exclusive.map((v) => 4 - pop[graph[v]]);

  function* complete(index) {
    if (index === exclusive.length) {
      yield graph;
      return;
    }
    const eligible = [];
    for (let j = index + 1; j < exclusive.length; j++) {
      if (degree[j]) eligible.push(j);
    }
    function* choose(start, missing) {
      if (missing === 0) {
        yield* complete(index + 1);
        return;
      }
      for (let i = start; i <= eligible.length - missing; i++) {
        const next = eligible[i];
        degree[next]--;
        addEdge(graph, exclusive[index], exclusive[next]);
        yield* choose(i + 1, missing - 1);
        removeEdge(graph, exclusive[index], exclusive[next]);
        degree[next]++;
      }
    }
    yield* choose(0, degree[index]);
  }
  yield* complete(0);
}

function* cores(common, left, right, outer) {
  const exclusive = [...left, ...right];
  const initial = new Uint16Array(order);
  for (const v of left) addEdge(initial, s, v);
  for (const v of right) addEdge(initial, t, v);
  if (common !== undefined) {
    addEdge(initial, s, common);
    addEdge(initial, t, common);
  }

  function* commonIncidences() {
    if (common === undefined) {
      yield initial;
      return;
    }
    for (let a = 0; a <= 2; a++) {
      for (let b = 0; b <= 2 - a; b++) {
        const graph = initial.slice();
        for (const v of [...left.slice(0, a), ...right.slice(0, b), ...outer.slice(0, 2 - a - b)]) {
          addEdge(graph, common, v);
        }
        yield graph;
      }
    }
  }

  const outerPairs = [];
  for (let i = 0; i < outer.length; i++) {
    for (let j = i + 1; j < outer.length; j++) outerPairs.push([outer[i], outer[j]]);
  }
  for (const pivot of commonIncidences()) {
    // Fix the labels of the outer vertices. In each exclusive family,
    // permutations within a common-incidence class sort the outer masks.
    const leftChoices = [...familyIncidences(left, outer, pivot)];
    const rightChoices = [...familyIncidences(right, outer, pivot)];
    for (let mask = 0; mask < 1 << outerPairs.length; mask++) {
      const outerGraph = pivot.slice();
      for (const i of vertices(mask)) addEdge(outerGraph, ...outerPairs[i]);
      const missing = outer.map((v) => 4 - pop[outerGraph[v]]);

      for (const a of leftChoices) {
        for (const b of rightChoices) {
          if (missing.some((degree, i) => a.degrees[i] + b.degrees[i] !== degree)) continue;
          const graph = outerGraph.slice();
          for (const [i, incidence] of [...a.masks, ...b.masks].entries()) {
            for (const j of vertices(incidence)) addEdge(graph, exclusive[i], outer[j]);
          }
          yield* finishExclusiveEdges(graph, exclusive);
        }
      }
    }
  }
}

function check(commonCount) {
  const common = commonCount === 1 ? split[0] : undefined;
  const left = split.slice(commonCount, 4);
  const right = split.slice(4, 8 - commonCount);
  const outer = split.slice(8 - commonCount);
  const counts = { cores: 0, cutCores: 0, longAssignments: 0, safeFive: 0 };
  for (const graph of cores(common, left, right, outer)) {
    counts.cores++;
    if (!obeysCoreCutBound(graph)) continue;
    counts.cutCores++;

    const options = Array.from(graph, (neighbors, v) => {
      if (v === s || v === t) return [];
      if (v === common) return [bit[s] | bit[t]];
      if (common !== undefined && (neighbors & bit[common]) && v < outer[0]) {
        // A proper 3-path would otherwise pass through this common arm.
        return [(left.includes(v) ? bit[s] : bit[t]) | bit[common]];
      }
      const first = neighbors & -neighbors;
      return vertices(neighbors ^ first).map((u) => first | bit[u]);
    });

    visitLongAssignments(graph, options, (groups) => {
      counts.longAssignments++;
      assert.ok(hasSafePath(graph, groups, 5), JSON.stringify({ graph: [...graph], groups: [...groups] }));
      counts.safeFive++;
    });
  }
  assert.equal(counts.longAssignments, counts.safeFive);
  return counts;
}

const zero = check(0);
assert.deepEqual(zero, { cores: 173308, cutCores: 136692, longAssignments: 10400, safeFive: 10400 });
console.log({ zero });
const one = check(1);
console.log({ one });
