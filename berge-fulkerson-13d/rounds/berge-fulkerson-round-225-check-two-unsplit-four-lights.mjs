import assert from 'node:assert/strict';

// Two unsplit vertices s,t, ten split vertices. If no ≤3-light
// matching exists, an unsafe four-light matching is a single proper
// path s-a-b-c-t; all its edges cross A/B around one used split seam x.
const order = 12;
const [s, t, b, a, c, x] = [...Array(6).keys()];
const extra = [...Array(order).keys()].slice(6);
const all = (1 << order) - 1;
const selectedPath = [[s, a], [a, b], [b, c], [c, t]];

function* subsets(items, size, start = 0, prefix = []) {
  if (size === 0) {
    yield prefix;
    return;
  }
  for (let i = start; i <= items.length - size; i++) {
    yield* subsets(items, size - 1, i + 1, [...prefix, items[i]]);
  }
}

function* graphsWithDegrees(vertices, degrees) {
  const remaining = [...degrees];
  function* complete(index, edges) {
    if (index === vertices.length) {
      yield edges;
      return;
    }
    const vertex = vertices[index];
    const eligible = [];
    for (let j = index + 1; j < vertices.length; j++) {
      if (remaining[j] === 0) continue;
      if ((vertex === s && vertices[j] === t) || (vertex === t && vertices[j] === s)) continue;
      eligible.push(j);
    }
    for (const choices of subsets(eligible, remaining[index])) {
      for (const neighbor of choices) remaining[neighbor]--;
      const next = choices.map((neighbor) => [vertex, vertices[neighbor]]);
      yield* complete(index + 1, edges.concat(next));
      for (const neighbor of choices) remaining[neighbor]++;
    }
  }
  yield* complete(0, []);
}

function adjacency(edges) {
  const graph = Array.from({ length: order }, () => []);
  for (const [edge, [u, v]] of edges.entries()) {
    graph[u].push([v, edge]);
    graph[v].push([u, edge]);
  }
  return graph;
}

function pop(mask) {
  let count = 0;
  for (; mask; mask &= mask - 1) count++;
  return count;
}

function coreCutBound(neighbors) {
  // A simple quartic graph automatically passes for shores of size 2,3.
  for (let shore = 1; shore <= all; shore++) {
    const size = pop(shore);
    if (size < 4 || size > 6) continue;
    let cut = 0;
    for (let scan = shore; scan; scan &= scan - 1) {
      const i = 31 - Math.clz32(scan & -scan);
      cut += pop(neighbors[i] & ~shore);
    }
    if (cut < 6) return false;
  }
  return true;
}

function* allCores() {
  for (let size = 4; size <= 7; size++) {
    const left = [s, b, t, ...extra.slice(0, size - 3)];
    const right = [a, c, ...extra.slice(size - 3)];
    for (const leftSides of subsets(left, 2)) {
      for (const rightSides of subsets(right, 2)) {
        const leftDegrees = left.map((v) => 4 - Number(v === s || v === t) - 2 * Number(v === b)
          - Number(leftSides.includes(v)));
        const rightDegrees = right.map((v) => 4 - 2 * Number(v === a || v === c) - Number(rightSides.includes(v)));
        for (const leftEdges of graphsWithDegrees(left, leftDegrees)) {
          for (const rightEdges of graphsWithDegrees(right, rightDegrees)) {
            const edges = [
              ...selectedPath, ...leftSides.map((v) => [x, v]), ...rightSides.map((v) => [x, v]),
              ...leftEdges, ...rightEdges,
            ];
            const graph = adjacency(edges);
            assert.ok(graph.every((neighbors) => neighbors.length === 4));
            const masks = graph.map((neighbors) => neighbors.reduce((mask, [v]) => mask | (1 << v), 0));
            if (!coreCutBound(masks)) continue;
            yield { graph, masks, leftSides };
          }
        }
      }
    }
  }
}

function hasSafeShortPath(graph, portGroup) {
  function separates(vertex, u, v) {
    return Boolean(portGroup[vertex] & (1 << u)) !== Boolean(portGroup[vertex] & (1 << v));
  }
  function safeFourPath(path, removed) {
    const visitedPath = new Set(path);
    for (let vertex = 0; vertex < order; vertex++) {
      // All seams outside the path are single in the residual graph.
      if (visitedPath.has(vertex)) continue;
      const [startNeighbor] = graph[vertex][0];
      let reached = (1 << vertex) | (1 << startNeighbor);
      let pending = 1 << startNeighbor;
      while (pending) {
        const bit = pending & -pending;
        pending ^= bit;
        for (const [next, edge] of graph[31 - Math.clz32(bit)]) {
          if ((reached & (1 << next)) || removed.has(edge)) continue;
          reached |= 1 << next;
          pending |= 1 << next;
        }
      }
      // The core has no residual unit bridge after deleting four edges.
      // At this seam the first neighbor's component must meet both groups.
      if (!graph[vertex].some(([v]) => (reached & (1 << v)) && separates(vertex, startNeighbor, v))) {
        return false;
      }
    }
    return true;
  }
  function scan(path, used, usedEdges) {
    const vertex = path.at(-1);
    if (vertex === t) return path.length < 5 || safeFourPath(path, usedEdges);
    if (path.length === 5) return false;
    for (const [neighbor, edge] of graph[vertex]) {
      if (used & (1 << neighbor)) continue;
      if (vertex !== s && !separates(vertex, path.at(-2), neighbor)) continue;
      if (scan([...path, neighbor], used | (1 << neighbor), new Set([...usedEdges, edge]))) return true;
    }
    return false;
  }
  return scan([s], 1 << s, new Set());
}

const counts = { cores: 0, assignments: 0 };
for (const { graph, masks, leftSides } of allCores()) {
  counts.cores++;
  const triangles = [...subsets([...Array(order).keys()], 3)].filter(([u, v, w]) => {
    return (masks[u] & (1 << v)) && (masks[u] & (1 << w)) && (masks[v] & (1 << w));
  });
  const groups = Array(order).fill(0);
  groups[x] = (1 << leftSides[0]) | (1 << leftSides[1]);
  const split = [...Array(order).keys()].filter((v) => v !== s && v !== t && v !== x);
  function crossesAt(v, p, q) {
    return Boolean(groups[v] & (1 << p)) !== Boolean(groups[v] & (1 << q));
  }
  function validTriangle(triangle) {
    if (triangle.some((v) => v !== s && v !== t && !groups[v])) return true;
    let passed = 0;
    let unsplit = 0;
    for (const [i, v] of triangle.entries()) {
      if (v === s || v === t) unsplit++;
      else if (crossesAt(v, triangle[(i + 1) % 3], triangle[(i + 2) % 3])) passed++;
    }
    // Passing through exactly one split creates a forbidden heavy
    // four-cycle. A lifted unit triangle needs two degree-four vertices.
    return passed >= 2 || (passed === 0 && unsplit >= 2);
  }
  function label(index) {
    if (index === split.length) {
      counts.assignments++;
      assert.ok(hasSafeShortPath(graph, groups), JSON.stringify({ graph, groups }));
      return;
    }
    const vertex = split[index];
    const [[first], ...other] = graph[vertex];
    for (const [neighbor] of other) {
      groups[vertex] = (1 << first) | (1 << neighbor);
      if (vertex === a && !crossesAt(a, s, b)) continue;
      if (vertex === b && !crossesAt(b, a, c)) continue;
      if (vertex === c && !crossesAt(c, b, t)) continue;
      if (triangles.every(validTriangle)) label(index + 1);
    }
    groups[vertex] = 0;
  }
  label(0);
}
assert.deepEqual(counts, { cores: 3948, assignments: 367008 });
console.log(counts);
