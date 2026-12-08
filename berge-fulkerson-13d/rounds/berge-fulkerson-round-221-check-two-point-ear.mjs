import assert from 'node:assert/strict';

// Round 221: a two-point four-type tree with port load three faces a
// four-point four-type tree. The latter's rank-six bad component is an
// odd Petersen subdivision, and its active graph has one extra ear.
// Use --full to check the case in which the whole rank-seven support is used.
const fullMode = process.argv.includes('--full');
const petersen = [];
for (let i = 0; i < 5; i++) {
  petersen.push([i, (i + 1) % 5], [i + 5, (i + 2) % 5 + 5], [i, i + 5]);
}

function adjacency(order, edges) {
  const graph = Array.from({ length: order }, () => []);
  for (const [i, [u, v]] of edges.entries()) {
    graph[u].push([v, i]);
    graph[v].push([u, i]);
  }
  return graph;
}

function* subsets(items, size, start = 0, prefix = []) {
  if (size === 0) {
    yield prefix;
    return;
  }
  for (let i = start; i <= items.length - size; i++) {
    yield* subsets(items, size - 1, i + 1, [...prefix, items[i]]);
  }
}

function matchings(graph, vertices) {
  const available = vertices.reduce((mask, vertex) => mask | (1 << vertex), 0);
  function search(remaining) {
    if (remaining === 0) return [[]];
    const firstBit = remaining & -remaining;
    const first = 31 - Math.clz32(firstBit);
    const result = [];
    for (const [neighbor, edge] of graph[first]) {
      const bit = 1 << neighbor;
      if (!(remaining & bit)) continue;
      for (const rest of search(remaining ^ firstBit ^ bit)) result.push([edge, ...rest]);
    }
    return result;
  }
  return search(available);
}

function* endpointLoads(minimum, total, prefix = [], index = 0) {
  if (index === minimum.length) {
    if (total === 0) yield prefix;
    return;
  }
  const reserve = minimum.slice(index + 1).reduce((sum, value) => sum + value, 0);
  for (let count = minimum[index]; count <= total - reserve; count++) {
    yield* endpointLoads(minimum, total - count, [...prefix, count], index + 1);
  }
}

function connectedComponents(graph, vertices, eligible = () => true) {
  const unseen = new Set(vertices);
  const components = [];
  while (unseen.size) {
    const [first] = unseen;
    const component = [first];
    unseen.delete(first);
    for (const vertex of component) {
      for (const [neighbor, edge] of graph[vertex]) {
        if (eligible(edge) && unseen.delete(neighbor)) component.push(neighbor);
      }
    }
    components.push(component);
  }
  return components;
}

function smallSupportBounds(graph) {
  const degree = graph.map((neighbors) => neighbors.length);
  if (degree.some((count) => count < 3)) return false;
  const adjacent = graph.map((neighbors) => neighbors.reduce((mask, [next]) => mask | (1 << next), 0));
  for (let i = 0; i < graph.length; i++) {
    for (let j = i + 1; j < graph.length; j++) {
      let outside = (adjacent[i] | adjacent[j]) & ~(1 << i | 1 << j);
      for (let count = 0; count < 3; count++) outside &= outside - 1;
      if (outside === 0) return false;
      if (!(adjacent[i] & (1 << j))) continue;
      // A nontriangle already has at least 9 - 2*2 external types.
      let common = (adjacent[i] & adjacent[j]) >>> (j + 1);
      while (common !== 0) {
        const bit = common & -common;
        const k = 32 - Math.clz32(bit) + j;
        if (degree[i] + degree[j] + degree[k] < 11) return false;
        common ^= bit;
      }
    }
  }
  return true;
}

function hasForbiddenThreeSeparator(graph) {
  const vertices = [...graph.keys()];
  for (const triple of subsets(vertices, 3)) {
    const components = connectedComponents(graph, vertices.filter((vertex) => !triple.includes(vertex)));
    if (components.length > 2) return true;
    if (components.length === 2 && components.every((component) => component.length > 1)) return true;
  }
  return false;
}

const petersenRows = matchings(adjacency(10, petersen), [...Array(10).keys()]);
assert.equal(petersenRows.length, 6);

function leftSubdivision(secondEdge, extraJoint) {
  let order = 10;
  const edges = [];
  const paths = petersen.map(([u, v], index) => {
    const joints = Number(index === 0) + Number(index === secondEdge) + Number(index === extraJoint);
    const vertices = [u];
    for (let j = 0; j < 2 * joints; j++) vertices.push(order++);
    vertices.push(v);
    const edgeIndices = [];
    for (let j = 1; j < vertices.length; j++) {
      edgeIndices.push(edges.length);
      edges.push([vertices[j - 1], vertices[j]]);
    }
    return { vertices, edgeIndices };
  });
  return { order, edges, paths };
}

function lift(rows, paths) {
  return rows.map((row) => paths.flatMap(({ edgeIndices }, index) => {
    const parity = row.includes(index) ? 0 : 1;
    return edgeIndices.filter((_, step) => step % 2 === parity);
  }));
}

function* rightAttachments(middle, multiplicities) {
  const remaining = [...multiplicities];
  function* assign(targets) {
    if (targets.length === 4) {
      // Reversing the path exchanges both terminal ports.
      if (targets[0] < targets[3] || (targets[0] === targets[3] && targets[1] <= targets[2])) {
        yield targets;
      }
      return;
    }
    for (const [index, vertex] of middle.entries()) {
      if (remaining[index] === 0) continue;
      remaining[index]--;
      yield* assign([...targets, vertex]);
      remaining[index]++;
    }
  }
  yield* assign([]);
}

function degreeTwoChains(graph, vertices) {
  const chains = [];
  const seen = new Set();
  for (const branch of vertices) {
    if (graph[branch].length === 2) continue;
    for (const [neighbor, firstEdge] of graph[branch]) {
      if (seen.has(firstEdge)) continue;
      const vertexList = [branch, neighbor];
      const edgeIndices = [firstEdge];
      seen.add(firstEdge);
      let previous = branch;
      let current = neighbor;
      while (graph[current].length === 2) {
        const [next, edge] = graph[current].find(([vertex]) => vertex !== previous);
        edgeIndices.push(edge);
        seen.add(edge);
        vertexList.push(next);
        previous = current;
        current = next;
      }
      chains.push({ vertices: vertexList, edgeIndices });
    }
  }
  return chains;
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

function* earCovers(order, rightVertices, allEdges, rightEdgeIndices, rightCutIndices) {
  const graph = Array.from({ length: order }, () => []);
  for (const edge of rightEdgeIndices) {
    const [u, v] = allEdges[edge];
    graph[u].push([v, edge]);
    graph[v].push([u, edge]);
  }
  if (rightVertices.some((vertex) => graph[vertex].length < 2)) return;
  for (const ear of degreeTwoChains(graph, rightVertices)) {
    // Off the bad component, consecutive internal vertices must be
    // exactly the isolated triple-edge components of the active 3-graph.
    if (ear.edgeIndices.length % 2 === 0) continue;
    const triples = ear.edgeIndices.filter((_, index) => index % 2 === 1);
    const omitted = new Set(ear.edgeIndices.filter((_, index) => index % 2 === 0));
    if (rightCutIndices.some((edge) => omitted.has(edge))) continue;
    const interior = new Set(ear.vertices.slice(1, -1));
    const component = rightVertices.filter((vertex) => !interior.has(vertex));
    const allEarEdges = new Set(ear.edgeIndices);
    const badGraph = graph.map((neighbors) => neighbors.filter(([, edge]) => !allEarEdges.has(edge)));
    const branch = component.filter((vertex) => badGraph[vertex].length === 3);
    if (branch.length !== 10 || component.some((vertex) => ![2, 3].includes(badGraph[vertex].length))) continue;
    if (connectedComponents(badGraph, component).length !== 1) continue;
    const paths = degreeTwoChains(badGraph, component);
    if (paths.length !== 15 || paths.some(({ edgeIndices }) => edgeIndices.length % 2 === 0)) continue;
    const compressedEdges = paths.map(({ vertices }) => [branch.indexOf(vertices[0]), branch.indexOf(vertices.at(-1))]);
    if (hasShortCycle(adjacency(10, compressedEdges))) continue;
    const compressedRows = matchings(adjacency(10, compressedEdges), [...Array(10).keys()]);
    assert.equal(compressedRows.length, 6);
    const rows = lift(compressedRows, paths).map((row) => row.concat(triples));
    const positive = new Set([...rightEdgeIndices.filter((edge) => !allEarEdges.has(edge)), ...triples]);
    yield { rows, positive, ear: ear.edgeIndices };
  }
}

function edgeMask(edges) {
  return edges.reduce((mask, edge) => mask | (1 << edge), 0);
}

function cycleMasks(difference, edges, order) {
  const graph = Array.from({ length: order }, () => []);
  for (let unused = difference; unused !== 0;) {
    const bit = unused & -unused;
    unused ^= bit;
    const [u, v] = edges[31 - Math.clz32(bit)];
    graph[u].push([v, bit]);
    graph[v].push([u, bit]);
  }
  const seen = new Set();
  const cycles = [];
  for (let first = 0; first < order; first++) {
    if (seen.has(first) || graph[first].length === 0) continue;
    const vertices = [first];
    seen.add(first);
    let mask = 0;
    let cycle = true;
    for (const vertex of vertices) {
      if (graph[vertex].length !== 2) cycle = false;
      for (const [neighbor, bit] of graph[vertex]) {
        mask |= bit;
        if (seen.has(neighbor)) continue;
        seen.add(neighbor);
        vertices.push(neighbor);
      }
    }
    if (cycle) cycles.push(mask);
  }
  return cycles;
}

function* exactCubicCovers(graph) {
  const vertices = [...graph.keys()];
  const rows = matchings(graph, vertices);
  if (rows.length < 6) return;
  if (rows.some((row) => {
    const matching = new Set(row);
    return connectedComponents(graph, vertices, (edge) => !matching.has(edge))
      .every((component) => component.length % 2 === 0);
  })) return;
  const remaining = Array(graph.length * 3 / 2).fill(2);
  function* select(start, chosen) {
    if (chosen.length === 6) {
      if (remaining.every((count) => count === 0)) yield chosen;
      return;
    }
    for (let i = start; i <= rows.length - (6 - chosen.length); i++) {
      const row = rows[i];
      if (row.some((edge) => remaining[edge] === 0)) continue;
      for (const edge of row) remaining[edge]--;
      yield* select(i + 1, [...chosen, row]);
      for (const edge of row) remaining[edge]++;
    }
  }
  yield* select(0, []);
}

function* fullCovers(order, rightVertices, allEdges, rightEdgeIndices) {
  const positive = new Set(rightEdgeIndices);
  const graph = Array.from({ length: order }, () => []);
  for (const edge of rightEdgeIndices) {
    const [u, v] = allEdges[edge];
    graph[u].push([v, edge]);
    graph[v].push([u, edge]);
  }
  if (rightVertices.some((vertex) => ![2, 3].includes(graph[vertex].length))) return;
  const branches = rightVertices.filter((vertex) => graph[vertex].length === 3);
  if (branches.length !== 12) return;
  const paths = degreeTwoChains(graph, rightVertices);
  if (paths.length !== 18) return;
  const core = [];
  for (const path of paths) {
    const first = branches.indexOf(path.vertices[0]);
    const last = branches.indexOf(path.vertices.at(-1));
    // With unit weights at both branch ends, the length must be odd.
    // A returning chain would leave a bridge at its only branch.
    if (first === last || path.edgeIndices.length % 2 === 0) return;
    core.push([first, last]);
  }
  for (const rows of exactCubicCovers(adjacency(12, core))) {
    yield { rows: lift(rows, paths), positive, ear: [] };
  }
}

function canCreateSecondZero(left, right, leftCut, rightCut, edges, order) {
  const crossingRight = right.filter((row) => row & rightCut);
  if (crossingRight.length !== 5) return false;
  return left.some((first) => crossingRight.some((second) => {
    const cycles = cycleMasks(first ^ second, edges, order);
    return cycles.some((cycle) => (cycle & leftCut) && !(cycle & rightCut));
  }));
}

const counts = {};
for (let secondEdge = 1; secondEdge < petersen.length; secondEdge++) {
  for (let extraJoint = -1; extraJoint < petersen.length; extraJoint++) {
    const left = leftSubdivision(secondEdge, extraJoint);
    for (const a of left.paths[0].vertices.slice(1, -1)) {
      for (const b of left.paths[secondEdge].vertices.slice(1, -1)) {
        const middle = [...Array(left.order).keys()].filter((vertex) => vertex !== a && vertex !== b);
        const order = left.order + 4;
        const right = [...Array(4).keys()].map((index) => left.order + index);
        const [c, x, y, d] = right;
        const middleIndices = [...left.edges.keys()].filter((edge) => !left.edges[edge].includes(a) && !left.edges[edge].includes(b));
        const leftCutIndices = [...left.edges.keys()].filter((edge) => !middleIndices.includes(edge));
        assert.equal(leftCutIndices.length, 4);
        const midEdges = middleIndices.map((edge) => left.edges[edge]);
        const middleGraph = adjacency(order, midEdges);
        const middleRows = matchings(middleGraph, middle);
        if (middleRows.length === 0) continue;
        assert.equal(middleRows.length, 2);
        const middleMasks = middleRows.map((row) => edgeMask(row.map((edge) => middleIndices[edge])));
        const leftGraph = adjacency(order, left.edges);
        const minRight = middle.map((vertex) => Math.max(3 - leftGraph[vertex].length, 2 - middleGraph[vertex].length, 0));
        const leftChord = left.edges.length;
        const rightPathStart = leftChord + 1;
        const leftRows = lift(petersenRows, left.paths).map((row) => edgeMask(row.concat([rightPathStart, rightPathStart + 2])));
        const leftCut = edgeMask(leftCutIndices);
        assert.equal(leftRows.every((row) => row & leftCut), true);
        const rightCutIndices = [0, 1, 2, 3].map((index) => rightPathStart + 3 + index);
        const rightCut = edgeMask(rightCutIndices);
        const rightEdges = [...middleIndices, rightPathStart, rightPathStart + 1, rightPathStart + 2, ...rightCutIndices];
        counts[middle.length] ??= {
          ...(fullMode ? { supports: 0, separatedSets: 0, remainingSets: 0 }
            : { supports: 0, separatedEars: 0, ears: 0, certificates: 0, oneExchange: 0 }),
        };
        const tally = counts[middle.length];
        for (const loads of endpointLoads(minRight, 4)) {
          for (const targets of rightAttachments(middle, loads)) {
            const edges = [...left.edges, [a, b], [c, x], [x, y], [y, d], ...right.map((vertex, i) => [vertex, targets[i]])];
            assert.ok(edges.length < 31);
            const mother = adjacency(order + 2, [
              ...edges, [a, order], [b, order], [c, order + 1], [d, order + 1], [order, order + 1],
            ]);
            if (!smallSupportBounds(mother)) continue;
            tally.supports++;
            let separates;
            const rightVertices = [...middle, ...right];
            const covers = fullMode ? fullCovers(order, rightVertices, edges, rightEdges)
              : earCovers(order, rightVertices, edges, rightEdges, rightCutIndices);
            for (const cover of covers) {
              separates ??= hasForbiddenThreeSeparator(mother);
              if (separates) {
                tally[fullMode ? 'separatedSets' : 'separatedEars']++;
                continue;
              }
              if (fullMode) {
                tally.remainingSets++;
                continue;
              }
              tally.ears++;
              const rightRows = cover.rows.map((row) => edgeMask(row.concat(leftChord)));
              const canSwitch = canCreateSecondZero(leftRows, rightRows, leftCut, rightCut, edges, order);
              for (const middleMask of middleMasks) {
                const full = middleMask | (1 << (rightPathStart + 1));
                const inFull = (edge) => full & (1 << edge);
                const activeGraph = adjacency(order, edges);
                const connected = connectedComponents(activeGraph, [...middle, ...right], (edge) => {
                  return cover.positive.has(edge) || inFull(edge);
                }).length === 1;
                if (!connected) continue;
                tally.certificates++;
                assert.ok(canSwitch, JSON.stringify({ a, b, c, d, middle, edges, ear: cover.ear }));
                tally.oneExchange++;
              }
            }
          }
        }
      }
    }
  }
}
console.table(counts);
if (fullMode) {
  assert.deepEqual(counts, {
    12: { supports: 30756, separatedSets: 56, remainingSets: 0 },
    14: { supports: 9888, separatedSets: 56, remainingSets: 0 },
  });
} else {
  assert.deepEqual(counts, {
    12: { supports: 30756, separatedEars: 96, ears: 56, certificates: 104, oneExchange: 104 },
    14: { supports: 9888, separatedEars: 64, ears: 24, certificates: 48, oneExchange: 48 },
  });
}
