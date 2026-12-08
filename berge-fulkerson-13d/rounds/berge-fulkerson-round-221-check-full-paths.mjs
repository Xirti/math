import assert from 'node:assert/strict';

// Round 221: both four-point trees use every path type and both active
// three-graphs consist of a rank-six obstruction plus one unused ear.
// Round 220 leaves only cases with exactly three middle-block matchings.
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

function liftRows(paths) {
  return petersenMatchings.map((matching) => paths.flatMap(({ edgeIndices }, index) => {
    const phase = matching.includes(index) ? 0 : 1;
    return edgeIndices.filter((_, step) => step % 2 === phase);
  }));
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

function blockTree(order, middle, edges, rank) {
  const graph = adjacency(order, edges);
  const root = middle[0];
  const visited = new Set([root]);
  const branches = [];
  const queue = [root];
  for (const parent of queue) {
    for (const [vertex, edge] of graph[parent]) {
      if (visited.has(vertex)) continue;
      visited.add(vertex);
      queue.push(vertex);
      branches.push({ vertex, parent, edge });
    }
  }
  assert.equal(visited.size, middle.length);
  const used = new Set(branches.map(({ edge }) => edge));
  const chords = [...edges.keys()].filter((edge) => !used.has(edge));
  assert.equal(chords.length, rank);
  return { root, branches: branches.reverse(), chords };
}

function canOneFactor(graph, vertices, rows, weights) {
  return rows.some((row) => {
    const selected = new Set(row);
    const evenFactors = connectedComponents(graph, vertices, (edge) => weights[edge] > Number(selected.has(edge)));
    return evenFactors.every((component) => component.length % 2 === 0);
  });
}

function* doubleCovers(rows, weights) {
  const remaining = weights.map((weight) => 2 * weight);
  // Repeated local matchings give repeated global empty rows, because the
  // inactive left end is a tree. Only distinct six-row sets can remain.
  function* pick(start, chosen) {
    if (chosen.length === 6) {
      if (remaining.every((weight) => weight === 0)) yield chosen;
      return;
    }
    for (let i = start; i <= rows.length - (6 - chosen.length); i++) {
      const row = rows[i];
      if (row.some((edge) => remaining[edge] === 0)) continue;
      for (const edge of row) remaining[edge]--;
      yield* pick(i + 1, [...chosen, row]);
      for (const edge of row) remaining[edge]++;
    }
  }
  yield* pick(0, []);
}

function* prescribedCuts(middle, initialLoads, terminal, terminalLoads) {
  const remaining = [...initialLoads];
  function* assign(index, edges) {
    if (index === terminal.length) {
      yield edges;
      return;
    }
    const targets = middle.filter((_, i) => remaining[i] > 0);
    for (const group of subsets(targets, terminalLoads[index])) {
      const labels = group.map((target) => middle.indexOf(target));
      for (const label of labels) remaining[label]--;
      yield* assign(index + 1, [...edges, ...group.map((target) => [terminal[index], target])]);
      for (const label of labels) remaining[label]++;
    }
  }
  yield* assign(0, []);
}

function* blockWeights(edges, vertices, residual, tree) {
  const weights = Array(edges.length).fill(0);
  const degree = [...residual];
  function* fill(index) {
    if (index === tree.chords.length) {
      const needed = [...degree];
      for (const { vertex, parent, edge } of tree.branches) {
        const weight = needed[vertex];
        if (weight > needed[parent]) return;
        weights[edge] = weight;
        needed[parent] -= weight;
      }
      if (needed[tree.root] === 0) yield [...weights];
      return;
    }
    const edge = tree.chords[index];
    const [u, v] = edges[edge];
    for (let weight = 0; weight <= Math.min(degree[u], degree[v]); weight++) {
      degree[u] -= weight;
      degree[v] -= weight;
      weights[edge] = weight;
      yield* fill(index + 1);
      degree[u] += weight;
      degree[v] += weight;
    }
  }
  if (vertices.every((vertex) => degree[vertex] >= 0)) yield* fill(0);
}

const petersenMatchings = matchings(adjacency(10, petersen), [...Array(10).keys()]);
assert.equal(petersenMatchings.length, 6);

function* leftFullPlusEar() {
  const first = petersen.findIndex((edge) => edge.includes(0) && edge.includes(4));
  const second = petersen.findIndex((edge) => edge.includes(1) && edge.includes(2));
  // Fix the middle edge 01 and use its stabilizer to fix the two distinct
  // port paths. At most two further joints fit within the 18-point bound.
  const options = [...petersen.keys()].filter((edge) => edge !== 0);
  const jointLists = [[], ...options.map((edge) => [edge])];
  for (const [i, first] of options.entries()) {
    for (const second of options.slice(i)) jointLists.push([first, second]);
  }
  for (const joints of jointLists) {
    let order = 10;
    const coreEdges = [];
    const paths = petersen.map(([u, v], index) => {
      const jointCount = Number(index === first) + Number(index === second)
        + joints.filter((joint) => joint === index).length;
      const vertices = [u];
      for (let j = 0; j < 2 * jointCount; j++) vertices.push(order++);
      vertices.push(v);
      const edgeIndices = [];
      for (let j = 1; j < vertices.length; j++) {
        edgeIndices.push(coreEdges.length);
        coreEdges.push([vertices[j - 1], vertices[j]]);
      }
      return { vertices, edgeIndices };
    });
    const portAt = (index, vertex) => {
      const path = paths[index].vertices;
      return path[0] === vertex ? path[1] : path.at(-2);
    };
    const ends = [portAt(first, 0), 0, 1, portAt(second, 1)];
    const inEnd = new Set(ends);
    const coreMiddle = [...Array(order).keys()].filter((vertex) => !inEnd.has(vertex));
    const leftCut = new Set([...coreEdges.keys()].filter((edge) => {
      return coreEdges[edge].filter((vertex) => inEnd.has(vertex)).length === 1;
    }));
    assert.equal(leftCut.size, 4);
    const coreRows = liftRows(paths);
    assert.equal(coreRows.filter((row) => row.every((edge) => !leftCut.has(edge))).length, 1);
    // The unused ear contains an even number of internal vertices,
    // matched in fixed triple-edge pairs in every left slot.
    for (let internal = 0; order + internal <= 18; internal += 2) {
      for (const [u, v] of subsets(coreMiddle, 2)) {
        if (internal === 0 && coreEdges.some((edge) => edge.includes(u) && edge.includes(v))) continue;
        const ear = [u, ...[...Array(internal).keys()].map((vertex) => order + vertex), v];
        const leftEdges = [...coreEdges];
        const fixed = [];
        for (let j = 1; j < ear.length; j++) {
          if (j % 2 === 0) fixed.push(leftEdges.length);
          leftEdges.push([ear[j - 1], ear[j]]);
        }
        const leftOrder = order + internal;
        const middle = [...Array(leftOrder).keys()].filter((vertex) => !inEnd.has(vertex));
        const middleIndices = [...leftEdges.keys()].filter((edge) => leftEdges[edge].every((vertex) => !inEnd.has(vertex)));
        const middleEdges = middleIndices.map((index) => leftEdges[index]);
        const grownOrder = leftOrder + 4;
        const middleGraph = adjacency(grownOrder, middleEdges);
        if (matchings(middleGraph, middle).length !== 3) continue;
        const tree = blockTree(grownOrder, middle, middleEdges, 4);
        const leftGraph = adjacency(grownOrder, leftEdges);
        const minRight = middle.map((vertex) => Math.max(0, 3 - leftGraph[vertex].length));
        if (minRight.reduce((sum, count) => sum + count, 0) > 4) continue;
        yield {
          ends, leftEdges, leftOrder, middle, middleEdges, middleIndices,
          tree, minRight, leftCut, leftRows: coreRows.map((row) => [...row, ...fixed]),
        };
      }
    }
  }
}

function hasRequiredComponentRanks(support, vertices) {
  // These necessary ranks retain the remaining Petersen and isolate all
  // triple-edge pairs. The subsequent exact row check needs no isomorphism filter.
  const components = connectedComponents(support, vertices);
  const ranks = components.map((component) => 1 - component.length
    + component.reduce((sum, vertex) => sum + support[vertex].length, 0) / 2);
  return ranks.filter((rank) => rank === 6).length === 1
    && components.every((component, i) => ranks[i] === 6 || (ranks[i] === 0 && component.length === 2));
}

function runFullCheck() {
  const counts = {};
  for (const layout of leftFullPlusEar()) {
    const { ends, leftEdges, leftOrder, middle, middleEdges, middleIndices, tree, minRight,
      leftCut, leftRows } = layout;
    const order = leftOrder + 4;
    const right = [...Array(4).keys()].map((vertex) => vertex + leftOrder);
    const rightPath = [[right[0], right[1]], [right[1], right[2]], [right[2], right[3]]];
    const leftZero = leftRows.find((row) => row.every((edge) => !leftCut.has(edge)));
    const leftZeroTypes = new Set(leftZero);
    const rightVertices = [...middle, ...right];
    const tally = counts[middle.length] ??= {
      layouts: 0, supports: 0, weights: 0, class2: 0, separators: 0,
      sixRowSets: 0, repeatedZero: 0,
    };
    tally.layouts++;
    for (const loads of endpointLoads(minRight, 4)) {
      for (const cut of prescribedCuts(middle, loads, right, [1, 1, 1, 1])) {
        const allEdges = [...leftEdges, ...cut, ...rightPath];
        const mother = adjacency(order + 2, [...allEdges, [ends[0], order], [ends[3], order],
          [right[0], order + 1], [right[3], order + 1], [order, order + 1]]);
        if (!smallSupportBounds(mother)) continue;
        tally.supports++;
        const activeEdges = [...cut, ...rightPath, ...middleEdges];
        const activeGraph = adjacency(order, activeEdges);
        const prefixWeights = [2, 1, 1, 2, 1, 1, 1];
        const residual = Array(order).fill(3);
        for (const [i, [, target]] of cut.entries()) residual[target] -= prefixWeights[i];
        let separates;
        for (const midWeights of blockWeights(middleEdges, middle, residual, tree)) {
          tally.weights++;
          const weights = [...prefixWeights, ...midWeights];
          const support = activeGraph.map((neighbors) => neighbors.filter(([, edge]) => weights[edge] > 0));
          if (!hasRequiredComponentRanks(support, rightVertices)) continue;
          const rows = matchings(support, rightVertices);
          if (rows.length < 6 || canOneFactor(support, rightVertices, rows, weights)) continue;
          tally.class2++;
          separates ??= hasForbiddenThreeSeparator(mother);
          if (separates) {
            tally.separators++;
            continue;
          }
          for (const cover of doubleCovers(rows, weights)) {
            tally.sixRowSets++;
            const zeroRows = cover.filter((row) => row.every((edge) => edge >= 4));
            assert.equal(zeroRows.length, 1);
            const rightZero = zeroRows[0];
            // Both terminal paths have unique perfect matchings. Equality
            // on the middle block is enough to make these global rows equal.
            const rightMiddle = rightZero.filter((edge) => edge >= prefixWeights.length);
            assert.ok(rightMiddle.every((edge) => leftZeroTypes.has(middleIndices[edge - prefixWeights.length])),
              'The two zero rows have different middle matchings');
            tally.repeatedZero++;
          }
        }
      }
    }
  }
  return counts;
}

const counts = runFullCheck();
assert.deepEqual(counts, {
  10: { layouts: 3, supports: 12654, weights: 36600, class2: 6, separators: 0,
    sixRowSets: 6, repeatedZero: 6 },
  12: { layouts: 55, supports: 36514, weights: 156948, class2: 12, separators: 0,
    sixRowSets: 12, repeatedZero: 12 },
  14: { layouts: 255, supports: 6120, weights: 39576, class2: 4, separators: 0,
    sixRowSets: 0, repeatedZero: 0 },
});
console.table(counts);
