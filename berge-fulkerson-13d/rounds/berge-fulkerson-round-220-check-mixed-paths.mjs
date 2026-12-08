import assert from 'node:assert/strict';

// The left end is a four-point tree with a four-type cut. Its active graph
// is an odd subdivision of Petersen. On the right, check a four-point tree
// with a five-type cut or a unicyclic block with a four-type cut.
// Use --cycle for the four-type unicyclic end. The default checks the path.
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

function branchSubdivision(firstPortEdge, secondPortEdge, extraJoint) {
  const edges = [];
  let order = 10;
  const paths = petersen.map(([u, v], index) => {
    const jointCount = Number(index === firstPortEdge) + Number(index === secondPortEdge)
      + Number(index === extraJoint);
    const vertices = [u];
    for (let j = 0; j < 2 * jointCount; j++) vertices.push(order++);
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

const petersenMatchings = matchings(adjacency(10, petersen), [...Array(10).keys()]);
assert.equal(petersenMatchings.length, 6);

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

function* rightCuts(middle, initialLoads, terminal) {
  // Each right path vertex has an attachment. Reversing the right path
  // interchanges positions 0/3 and 1/2 for the one additional cut type.
  for (const repeated of [0, 1]) {
    const terminalLoads = terminal.map((_, index) => index === repeated ? 2 : 1);
    yield* prescribedCuts(middle, initialLoads, terminal, terminalLoads);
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

function* cubicWeights(order, cut, terminal, middle, middleEdges, tree) {
  const cutWeights = Array(cut.length).fill(0);
  const remaining = Array(order).fill(0);
  const incident = terminal.map((vertex) => [...cut.keys()].filter((index) => cut[index][0] === vertex));
  function* fillCut(index, loads, pathWeights) {
    if (index === terminal.length) {
      for (const vertex of middle) remaining[vertex] = 3;
      for (const [edge, [, target]] of cut.entries()) remaining[target] -= cutWeights[edge];
      for (const mid of blockWeights(middleEdges, middle, remaining, tree)) {
        yield [...cutWeights, ...pathWeights, ...mid];
      }
      return;
    }
    const edges = incident[index];
    if (loads[index] < edges.length) return;
    const [first, second] = edges;
    if (second === undefined) {
      cutWeights[first] = loads[index];
      yield* fillCut(index + 1, loads, pathWeights);
      return;
    }
    for (let weight = 1; weight < loads[index]; weight++) {
      cutWeights[first] = weight;
      cutWeights[second] = loads[index] - weight;
      yield* fillCut(index + 1, loads, pathWeights);
    }
  }
  // Positive weights on five cut types give even total cut weight at
  // least six. The three terminal path weights therefore sum to at most 3.
  for (let a = 0; a <= 2; a++) {
    for (let b = 0; a + b <= 2; b++) {
      for (let c = 0; b + c <= 2 && a + b + c <= 3; c++) {
        yield* fillCut(0, [3 - a, 3 - a - b, 3 - b - c, 3 - c], [a, b, c]);
      }
    }
  }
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

function canSwitch(order, allEdges, left, right, leftCut, rightCut) {
  const difference = new Set(left);
  for (const edge of right) {
    if (!difference.delete(edge)) difference.add(edge);
  }
  const graph = Array.from({ length: order }, () => []);
  for (const edge of difference) {
    const [u, v] = allEdges[edge];
    graph[u].push([v, edge]);
    graph[v].push([u, edge]);
  }
  const marked = new Set();
  const queue = [];
  for (const edge of leftCut) {
    if (!difference.has(edge)) continue;
    for (const vertex of allEdges[edge]) {
      if (marked.has(vertex)) continue;
      marked.add(vertex);
      queue.push(vertex);
    }
  }
  for (const vertex of queue) {
    for (const [next, edge] of graph[vertex]) {
      if (rightCut.has(edge)) return false;
      if (marked.has(next)) continue;
      marked.add(next);
      queue.push(next);
    }
  }
  return true;
}

const extraJointOptions = [-1, ...petersen.keys()].filter((index) => index !== 0);
const otherBranchEdges = (vertex) => [...petersen.keys()].filter((index) => index !== 0 && petersen[index].includes(vertex));
// In the two-set model, 0 and 1 are disjoint pairs. Independent swaps
// within those pairs fix 0 and 1 and independently swap their other edges.
const firstPortEdge = otherBranchEdges(0)[0];
const secondPortEdge = otherBranchEdges(1)[0];
function* leftLayouts(rightOrder) {
  for (const extraJoint of extraJointOptions) {
    // By Petersen's edge transitivity, the two internal left vertices
    // are 0 and 1. The ports are first interior points on incident paths.
    const left = branchSubdivision(firstPortEdge, secondPortEdge, extraJoint);
    const a = left.paths[firstPortEdge].vertices.find((vertex, index, path) => {
      return vertex >= 10 && [path[index - 1], path[index + 1]].includes(0);
    });
    const b = left.paths[secondPortEdge].vertices.find((vertex, index, path) => {
      return vertex >= 10 && [path[index - 1], path[index + 1]].includes(1);
    });
    const leftTerminal = [a, 0, 1, b];
    const middle = [...Array(left.order).keys()].filter((vertex) => !leftTerminal.includes(vertex));
    const order = left.order + rightOrder;
    const middleEdges = left.edges.filter((edge) => edge.every((vertex) => middle.includes(vertex)));
    const leftCut = new Set([...left.edges.keys()].filter((edge) => {
      return left.edges[edge].filter((vertex) => leftTerminal.includes(vertex)).length === 1;
    }));
    assert.equal(leftCut.size, 4);
    const middleGraph = adjacency(order, middleEdges);
    assert.equal(matchings(middleGraph, middle).length, 1);
    const leftRows = liftRows(left.paths);
    assert.equal(leftRows.filter((row) => row.every((edge) => !leftCut.has(edge))).length, 1);
    const leftTerminalMatching = [
      left.edges.findIndex((edge) => edge.includes(a) && edge.includes(0)),
      left.edges.findIndex((edge) => edge.includes(b) && edge.includes(1)),
    ];
    assert.ok(leftTerminalMatching.every((edge) => edge >= 0));
    const leftGraph = adjacency(order, left.edges);
    const tree = blockTree(order, middle, middleEdges, 3);
    const minRight = middle.map((vertex) => Math.max(3 - leftGraph[vertex].length, 2 - middleGraph[vertex].length, 0));
    yield {
      left, ports: [a, b], leftTerminal, middle, middleEdges,
      leftCut, leftRows, leftTerminalMatching, tree, minRight, order,
    };
  }
}

function runPathCheck() {
  const counts = {};
  const survivors = [];
  for (const { left, ports, leftTerminal, middle, middleEdges, leftCut, leftRows,
    leftTerminalMatching, tree, minRight, order } of leftLayouts(4)) {
    const [a, b] = ports;
    const [c, x, y, d] = [...Array(4).keys()].map((index) => left.order + index);
    const rightTerminal = [c, x, y, d];
    const rightPath = [[c, x], [x, y], [y, d]];
    const motherOrder = order + 2;
    counts[middle.length] ??= {
      supports: 0, class2Weights: 0, separatedWeights: 0, sixRowSets: 0, reduced: 0, survivors: 0,
    };
    const tally = counts[middle.length];
    for (const loads of endpointLoads(minRight, 5)) {
      for (const cut of rightCuts(middle, loads, rightTerminal)) {
        const allEdges = [...left.edges, ...cut, ...rightPath];
        const mother = adjacency(motherOrder, [
          ...allEdges, [a, order], [b, order], [c, order + 1], [d, order + 1], [order, order + 1],
        ]);
        if (!smallSupportBounds(mother)) continue;
        tally.supports++;
        const rightVertices = [...middle, ...rightTerminal];
        const activeEdges = [...cut, ...rightPath, ...middleEdges];
        const activeGraph = adjacency(order, activeEdges);
        const activeIndices = [
          ...cut.map((_, index) => left.edges.length + index),
          ...rightPath.map((_, index) => left.edges.length + cut.length + index),
          ...middleEdges.map((edge) => left.edges.indexOf(edge)),
        ];
        const rightCut = new Set(activeIndices.slice(0, cut.length));
        const fullLeft = leftRows.filter((row) => row.some((edge) => leftCut.has(edge)))
          .map((row) => [...row, left.edges.length + cut.length, allEdges.length - 1]);
        let separates;
        for (const weights of cubicWeights(order, cut, rightTerminal, middle, middleEdges, tree)) {
          const support = activeGraph.map((neighbors) => neighbors.filter(([, edge]) => weights[edge] > 0));
          const rows = matchings(support, rightVertices);
          if (rows.length < 6 || canOneFactor(support, rightVertices, rows, weights)) continue;
          tally.class2Weights++;
          separates ??= hasForbiddenThreeSeparator(mother);
          if (separates) {
            tally.separatedWeights++;
            continue;
          }
          for (const cover of doubleCovers(rows, weights)) {
            tally.sixRowSets++;
            const changed = cover.some((row) => {
              if (row.every((edge) => edge >= cut.length)) return true;
              const right = [...row.map((edge) => activeIndices[edge]), ...leftTerminalMatching];
              return fullLeft.some((leftRow) => canSwitch(order, allEdges, leftRow, right, leftCut, rightCut));
            });
            if (changed) {
              tally.reduced++;
            } else {
              tally.survivors++;
              survivors.push({ middle, leftTerminal, rightTerminal, allEdges, activeIndices, weights, cover });
            }
          }
        }
      }
    }
  }

  console.table(counts);
  assert.deepEqual(survivors, []);
  assert.deepEqual(counts, {
    10: { supports: 12342, class2Weights: 18, separatedWeights: 0, sixRowSets: 18, reduced: 18, survivors: 0 },
    12: { supports: 14328, class2Weights: 20, separatedWeights: 0, sixRowSets: 16, reduced: 16, survivors: 0 },
  });
}

function* permutations(items) {
  if (items.length === 0) {
    yield [];
    return;
  }
  for (const [index, item] of items.entries()) {
    const rest = items.filter((_, i) => i !== index);
    for (const suffix of permutations(rest)) yield [item, ...suffix];
  }
}

function cycleTerminalShapes(order) {
  const vertices = [...Array(order).keys()];
  const nonports = vertices.slice(2);
  const types = [...subsets(vertices, 2)];
  const typeIndex = Array.from({ length: order }, () => Array(order));
  for (const [index, [u, v]] of types.entries()) {
    typeIndex[u][v] = index;
    typeIndex[v][u] = index;
  }
  const relabelings = [];
  for (const ports of [[0, 1], [1, 0]]) {
    for (const rest of permutations(nonports)) relabelings.push([...ports, ...rest]);
  }
  const shapes = [];
  for (const edges of subsets(types, order)) {
    const graph = adjacency(order, edges);
    // Six-point ends consume no simple-degree excess. Adjacent ports
    // would then form a forbidden triangle with the small-side vertex.
    if (order === 6 && (edges.some(([u, v]) => u === 0 && v === 1)
      || graph.some((neighbors, vertex) => neighbors.length > (vertex < 2 ? 2 : 3)))) continue;
    if (connectedComponents(graph, vertices).length !== 1) continue;
    const rows = matchings(graph, vertices);
    if (rows.length === 0 || matchings(graph, nonports).length === 0) continue;
    const code = edges.reduce((mask, [u, v]) => mask | (1 << typeIndex[u][v]), 0);
    const minimal = relabelings.every((labels) => {
      const image = edges.reduce((mask, [u, v]) => mask | (1 << typeIndex[labels[u]][labels[v]]), 0);
      return code <= image;
    });
    if (minimal) {
      assert.ok(rows.length <= 2);
      shapes.push({ edges, rows, degree: graph.map((neighbors) => neighbors.length) });
    }
  }
  return shapes;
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

function* cycleCubicWeights(order, cut, ends, middle, terminalEdges, midEdges, terminalTree, midTree) {
  const cutWeights = Array(cut.length).fill(0);
  const degree = Array(order).fill(3);
  function* assign(index) {
    if (index === cut.length) {
      for (const terminal of blockWeights(terminalEdges, ends, degree, terminalTree)) {
        for (const middleWeights of blockWeights(midEdges, middle, degree, midTree)) {
          yield [...cutWeights, ...terminal, ...middleWeights];
        }
      }
      return;
    }
    const [u, v] = cut[index];
    for (let weight = 1; weight <= Math.min(degree[u], degree[v]); weight++) {
      cutWeights[index] = weight;
      degree[u] -= weight;
      degree[v] -= weight;
      yield* assign(index + 1);
      degree[u] += weight;
      degree[v] += weight;
    }
  }
  yield* assign(0);
}

function uncoveredPhases(switches, terminalRows) {
  const missed = [];
  for (let mask = 0; mask < (terminalRows === 2 ? 64 : 1); mask++) {
    // The six-row left pool has integral half-sum on the right end.
    // Two right matchings differ on its unique even cycle, so the phase
    // one count must be even. The switch map omits the fixed zero row.
    let parity = 0;
    for (let slot = 0; slot < 6; slot++) parity ^= (mask >> slot) & 1;
    if (parity !== 0) continue;
    if (switches.some(([slot, phases]) => phases[(mask >> slot) & 1])) continue;
    missed.push(mask);
  }
  return missed;
}

function runCycleCheck() {
  const counts = {};
  const survivors = [];
  for (const rightOrder of [4, 6]) {
    const shapes = cycleTerminalShapes(rightOrder);
    for (const layout of leftLayouts(rightOrder)) {
      const { left, ports, leftTerminal, leftTerminalMatching,
        middle, middleEdges, tree, leftCut, leftRows, order, minRight } = layout;
      const [a, b] = ports;
      const ends = [...Array(rightOrder).keys()].map((index) => left.order + index);
      const rightPorts = ends.slice(0, 2);
      const key = middle.length + '/' + rightOrder;
      counts[key] ??= {
        shapes: shapes.length, supports: 0, class2Weights: 0, separatedWeights: 0, sixRowSets: 0, reduced: 0, survivors: 0,
      };
      const tally = counts[key];
      for (const shape of shapes) {
        const terminalEdges = shape.edges.map(([u, v]) => [ends[u], ends[v]]);
        const terminalTree = blockTree(order, ends, terminalEdges, 1);
        const minimum = shape.degree.map((degree, i) => Math.max(0, (i < 2 ? 2 : 3) - degree));
        for (const terminalLoads of endpointLoads(minimum, 4)) {
          for (const middleLoads of endpointLoads(minRight, 4)) {
            for (const cut of prescribedCuts(middle, middleLoads, ends, terminalLoads)) {
              const allEdges = [...left.edges, ...cut, ...terminalEdges];
              const mother = adjacency(order + 2, [
                ...allEdges, [a, order], [b, order], [rightPorts[0], order + 1],
                [rightPorts[1], order + 1], [order, order + 1],
              ]);
              if (!smallSupportBounds(mother)) continue;
              tally.supports++;
              const rightVertices = [...middle, ...ends];
              const activeEdges = [...cut, ...terminalEdges, ...middleEdges];
              const activeGraph = adjacency(order, activeEdges);
              const terminalOffset = left.edges.length + cut.length;
              const activeIndices = [
                ...cut.map((_, index) => left.edges.length + index),
                ...terminalEdges.map((_, index) => terminalOffset + index),
                ...middleEdges.map((edge) => left.edges.indexOf(edge)),
              ];
              const rightCut = new Set(activeIndices.slice(0, cut.length));
              const leftRowPhases = leftRows.flatMap((row, slot) => {
                if (row.every((edge) => !leftCut.has(edge))) return [];
                return [[slot, shape.rows.map((phase) => [...row, ...phase.map((edge) => terminalOffset + edge)])]];
              });
              let separates;
              const testableRows = new Map();
              for (const weights of cycleCubicWeights(order, cut, ends, middle, terminalEdges, middleEdges, terminalTree, tree)) {
                const support = activeGraph.map((neighbors) => neighbors.filter(([, edge]) => weights[edge] > 0));
                const rows = matchings(support, rightVertices);
                if (rows.length < 6 || canOneFactor(support, rightVertices, rows, weights)) continue;
                tally.class2Weights++;
                separates ??= hasForbiddenThreeSeparator(mother);
                if (separates) {
                  tally.separatedWeights++;
                  continue;
                }
                for (const cover of doubleCovers(rows, weights)) {
                  tally.sixRowSets++;
                  let missed = [];
                  if (cover.every((row) => row.some((edge) => edge < cut.length))) {
                    const switches = leftRowPhases.map(([slot, phases]) => {
                      return [slot, phases.map((leftRow) => cover.some((row) => {
                        const rowKey = row.join(',');
                        if (!testableRows.has(rowKey)) {
                          testableRows.set(rowKey, [...row.map((edge) => activeIndices[edge]), ...leftTerminalMatching]);
                        }
                        return canSwitch(order, allEdges, leftRow, testableRows.get(rowKey), leftCut, rightCut);
                      }))];
                    });
                    missed = uncoveredPhases(switches, shape.rows.length);
                  }
                  if (missed.length === 0) {
                    tally.reduced++;
                  } else {
                    tally.survivors++;
                    survivors.push({ middle, leftTerminal, ends, allEdges, activeIndices, weights, cover, missed });
                  }
                }
              }
            }
          }
        }
      }
    }
  }
  console.table(counts);
  assert.deepEqual(survivors, []);
  assert.deepEqual(counts, {
    '10/4': { shapes: 4, supports: 3110, class2Weights: 12, separatedWeights: 0, sixRowSets: 12, reduced: 12, survivors: 0 },
    '12/4': { shapes: 4, supports: 1080, class2Weights: 0, separatedWeights: 0, sixRowSets: 0, reduced: 0, survivors: 0 },
    '10/6': { shapes: 13, supports: 5272, class2Weights: 12, separatedWeights: 0, sixRowSets: 12, reduced: 12, survivors: 0 },
    '12/6': { shapes: 13, supports: 1952, class2Weights: 2, separatedWeights: 0, sixRowSets: 0, reduced: 0, survivors: 0 },
  });
}

if (process.argv.includes('--cycle')) {
  runCycleCheck();
} else {
  runPathCheck();
}
