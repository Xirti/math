import assert from 'node:assert/strict';

// Both end blocks are two-point trees with cut load three at each port.
// Their active class-2 supports are odd Petersen subdivisions without the
// terminal chord. The two terminal ports occupy different expanded edges.
// At most three double-edge joints fit the middle's fourteen-vertex bound.
const petersen = [];
for (let i = 0; i < 5; i++) {
  petersen.push([i, (i + 1) % 5], [i + 5, (i + 2) % 5 + 5], [i, i + 5]);
}

function adjacency(order, edges) {
  const graph = Array.from({ length: order }, () => []);
  for (const [index, [u, v]] of edges.entries()) {
    graph[u].push([v, index]);
    graph[v].push([u, index]);
  }
  return graph;
}

function matchings(graph, vertices) {
  let unmatched = 0;
  for (const vertex of vertices) unmatched |= 1 << vertex;

  function visit(remaining) {
    if (remaining === 0) return [[]];
    const firstBit = remaining & -remaining;
    const first = 31 - Math.clz32(firstBit);
    const result = [];
    for (const [neighbor, edge] of graph[first]) {
      const neighborBit = 1 << neighbor;
      if (!(remaining & neighborBit)) continue;
      for (const rest of visit(remaining ^ firstBit ^ neighborBit)) {
        result.push([edge, ...rest]);
      }
    }
    return result;
  }

  return visit(unmatched);
}

const petersenVertices = Array.from({ length: 10 }, (_, i) => i);
const petersenMatchings = matchings(adjacency(10, petersen), petersenVertices);
assert.equal(petersenMatchings.length, 6);

function subdivide(lengths) {
  let order = 10;
  const edges = [];
  const paths = petersen.map(([u, v], index) => {
    const vertices = [u];
    for (let step = 1; step < lengths[index]; step++) vertices.push(order++);
    vertices.push(v);
    const edgeIndices = [];
    for (let step = 1; step < vertices.length; step++) {
      edgeIndices.push(edges.length);
      edges.push([vertices[step - 1], vertices[step]]);
    }
    return { vertices, edgeIndices };
  });
  return { order, edges, paths };
}

function liftMatchings(reducedMatchings, paths) {
  return reducedMatchings.map((matching) => {
    const selected = new Set(matching);
    return paths.flatMap(({ edgeIndices }, index) => {
      // From a branch the successive weights are one, two, one, ... .
      // An included reduced edge uses the phase through both branches.
      const parity = selected.has(index) ? 0 : 1;
      return edgeIndices.filter((_, step) => step % 2 === parity);
    });
  });
}

function hasShortCycle(graph) {
  for (const [vertex, neighbors] of graph.entries()) {
    const seen = new Set([vertex]);
    for (const [neighbor] of neighbors) {
      if (seen.has(neighbor)) return true;
      seen.add(neighbor);
    }
    for (const [neighbor] of neighbors) {
      for (const [next] of graph[neighbor]) {
        if (next === vertex) continue;
        if (seen.has(next)) return true;
        seen.add(next);
      }
    }
  }
  return false;
}

function compressPetersen(order, edges, vertices) {
  const graph = adjacency(order, edges);
  if (vertices.some((vertex) => ![2, 3].includes(graph[vertex].length))) return null;
  const branches = vertices.filter((vertex) => graph[vertex].length === 3);
  if (branches.length !== 10) return null;
  const branchIndices = new Map(branches.map((vertex, index) => [vertex, index]));
  const reduced = [];
  const paths = [];
  for (const [index, branch] of branches.entries()) {
    for (const [neighbor, firstEdge] of graph[branch]) {
      let previous = branch;
      let current = neighbor;
      const edgeIndices = [firstEdge];
      while (graph[current].length === 2) {
        const [next, edge] = graph[current].find(([vertex]) => vertex !== previous);
        previous = current;
        current = next;
        edgeIndices.push(edge);
      }
      if (current === branch || edgeIndices.length % 2 !== 1) return null;
      const endIndex = branchIndices.get(current);
      if (endIndex === undefined) return null;
      if (index < endIndex) {
        reduced.push([index, endIndex]);
        paths.push({ edgeIndices });
      }
    }
  }
  if (reduced.length !== 15 || paths.flatMap(({ edgeIndices }) => edgeIndices).length !== edges.length) {
    return null;
  }
  const reducedGraph = adjacency(10, reduced);
  // A simple cubic graph on ten vertices with girth at least five is Petersen.
  if (hasShortCycle(reducedGraph)) return null;
  const reducedMatchings = matchings(reducedGraph, petersenVertices);
  assert.equal(reducedMatchings.length, 6);
  return liftMatchings(reducedMatchings, paths);
}

function smallSupportBounds(graph) {
  if (graph.some((neighbors) => neighbors.length < 3)) return false;
  for (let i = 0; i < graph.length; i++) {
    for (let j = i + 1; j < graph.length; j++) {
      const external = new Set([...graph[i], ...graph[j]].map(([neighbor]) => neighbor));
      external.delete(i);
      external.delete(j);
      if (external.size < 4) return false;
      for (let k = j + 1; k < graph.length; k++) {
        const shore = new Set([i, j, k]);
        let boundary = 0;
        for (const vertex of shore) {
          boundary += graph[vertex].filter(([neighbor]) => !shore.has(neighbor)).length;
        }
        if (boundary < 5) return false;
      }
    }
  }
  return true;
}

function hasForbiddenThreeSeparator(graph) {
  for (let i = 0; i < graph.length; i++) {
    for (let j = i + 1; j < graph.length; j++) {
      for (let k = j + 1; k < graph.length; k++) {
        const unseen = new Set(graph.keys());
        for (const removed of [i, j, k]) unseen.delete(removed);
        const sizes = [];
        while (unseen.size > 0) {
          const [first] = unseen;
          const component = [first];
          unseen.delete(first);
          for (const vertex of component) {
            for (const [neighbor] of graph[vertex]) {
              if (unseen.delete(neighbor)) component.push(neighbor);
            }
          }
          sizes.push(component.length);
        }
        if (sizes.length > 2 || (sizes.length === 2 && Math.min(...sizes) > 1)) return true;
      }
    }
  }
  return false;
}

function canSwitchTwoPairs(order, edges, leftRows, rightRows, leftPort, rightPort) {
  const separate = leftRows.map((left) => rightRows.map((right) => {
    const difference = new Set(left);
    for (const edge of right) {
      if (!difference.delete(edge)) difference.add(edge);
    }
    const graph = adjacency(order, [...difference].map((edge) => edges[edge]));
    const cycle = [leftPort];
    const seen = new Set(cycle);
    for (const vertex of cycle) {
      for (const [neighbor] of graph[vertex]) {
        if (seen.has(neighbor)) continue;
        seen.add(neighbor);
        cycle.push(neighbor);
      }
    }
    return !seen.has(rightPort);
  }));

  for (let i = 0; i < leftRows.length; i++) {
    for (let j = 0; j < rightRows.length; j++) {
      if (!separate[i][j]) continue;
      for (let k = i + 1; k < leftRows.length; k++) {
        if (separate[k].some((value, index) => value && index !== j)) return true;
      }
    }
  }
  return false;
}

const counts = {};
for (let secondEdge = 1; secondEdge < petersen.length; secondEdge++) {
  // Edge transitivity fixes the first expanded port edge at index zero.
  // A third joint can lengthen either port edge or subdivide any other edge.
  for (let extraEdge = -1; extraEdge < petersen.length; extraEdge++) {
    const lengths = petersen.map((_, index) => {
      return 1 + 2 * (Number(index === 0) + Number(index === secondEdge) + Number(index === extraEdge));
    });
    const left = subdivide(lengths);
    for (const a of left.paths[0].vertices.slice(1, -1)) {
      for (const b of left.paths[secondEdge].vertices.slice(1, -1)) {
        const c = left.order;
        const d = left.order + 1;
        const order = left.order + 2;
        const middle = Array.from({ length: left.order }, (_, vertex) => vertex)
          .filter((vertex) => vertex !== a && vertex !== b);
        const isLeftCut = (edge) => edge.includes(a) || edge.includes(b);
        const middleEdges = left.edges.filter((edge) => !isLeftCut(edge));
        const leftCut = left.edges.filter(isLeftCut);
        const leftEdges = middleEdges.concat(leftCut);
        const leftGraph = adjacency(order, leftEdges);
        const middleGraph = adjacency(order, middleEdges);
        const middleMatchings = matchings(middleGraph, middle);
        // F restricts to a middle perfect matching. The forced-tail argument
        // shows there are exactly two whenever such a matching exists.
        if (middleMatchings.length === 0) continue;
        assert.equal(middleMatchings.length, 2);

        const leftIndices = left.edges.map((edge) => leftEdges.indexOf(edge));
        const leftRows = liftMatchings(petersenMatchings, left.paths)
          .map((matching) => matching.map((edge) => leftIndices[edge]));
        const targets = middle.filter((vertex) => middleGraph[vertex].length < 3);
        const pairs = targets.flatMap((vertex, index) => {
          return targets.slice(index + 1).map((neighbor) => [vertex, neighbor]);
        });
        for (const [index, [x, y]] of pairs.entries()) {
          // The two right ports can be interchanged without affecting any test.
          for (const [z, w] of pairs.slice(index)) {
            const rightCut = [[c, x], [c, y], [d, z], [d, w]];
            const rightCutGraph = adjacency(order, rightCut);
            const enoughTypes = middle.every((vertex) => {
              const rightDegree = middleGraph[vertex].length + rightCutGraph[vertex].length;
              const motherDegree = leftGraph[vertex].length + rightCutGraph[vertex].length;
              return rightDegree >= 2 && rightDegree <= 3 && motherDegree >= 3;
            });
            if (!enoughTypes) continue;
            const rightRows = compressPetersen(order, middleEdges.concat(rightCut), [...middle, c, d]);
            if (!rightRows) continue;

            const edges = [...leftEdges, ...rightCut, [a, b], [c, d]];
            const motherGraph = adjacency(order + 2, [
              ...edges, [a, order], [b, order], [c, order + 1], [d, order + 1], [order, order + 1],
            ]);
            if (!smallSupportBounds(motherGraph)) continue;

            counts[middle.length] ??= { completions: 0, separated: 0, switchable: 0 };
            const tally = counts[middle.length];
            tally.completions++;
            if (hasForbiddenThreeSeparator(motherGraph)) {
              tally.separated++;
              continue;
            }

            const leftFullRows = leftRows.map((matching) => [...matching, edges.length - 1]);
            const rightFullRows = rightRows.map((matching) => [
              ...matching.map((edge) => edge < middleEdges.length ? edge : edge + leftCut.length),
              edges.length - 2,
            ]);
            assert.ok(canSwitchTwoPairs(order, edges, leftFullRows, rightFullRows, a, c),
              `No two disjoint row pairs for ${JSON.stringify({ a, b, c, d, edges })}`);
            tally.switchable++;
          }
        }
      }
    }
  }
}

assert.deepEqual(counts, {
  12: { completions: 60, separated: 20, switchable: 40 },
  14: { completions: 24, separated: 8, switchable: 16 },
});
console.table(counts);
