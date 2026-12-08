import assert from "node:assert/strict";

function choose(items, count, start = 0) {
  if (count === 0) return [[]];
  return items.slice(start).flatMap((item, i) =>
    choose(items, count - 1, start + i + 1).map(rest => [item, ...rest]));
}

function permutations(items) {
  if (items.length === 0) return [[]];
  return items.flatMap((item, i) =>
    permutations(items.filter((_, j) => i !== j)).map(rest => [item, ...rest]));
}

function cardinality(mask) {
  return mask.toString(2).replaceAll("0", "").length;
}

const ports = [0, 1, 2, 3, 4, 5];
const masks = Array.from({ length: 64 }, (_, i) => i);
const triples = masks.filter(mask => cardinality(mask) === 3);
const states = triples.flatMap((a, i) => triples.slice(i).map(b => [a, b]))
  .concat(masks.filter(mask => cardinality(mask) === 5).map(mask => [mask]));
const stateIndex = new Map(states.map((state, i) => [state.join(","), i]));
const permutationsOfMasks = permutations(ports).map(permutation => masks.map(mask =>
  permutation.reduce((image, p, i) => image | ((mask >> i & 1) << p), 0)));

function has(menu, i) {
  assert(i !== undefined);
  return (menu >> BigInt(i) & 1n) === 1n;
}

function rowsOf(state) {
  const rows = [...state];
  for (const p of ports) {
    const used = state.filter(mask => mask >> p & 1).length;
    for (let i = used; i < 2; i++) rows.push(1 << p);
  }
  assert.equal(rows.length, 8);
  return rows;
}

function capMenus(order) {
  const vertices = Array.from({ length: order }, (_, i) => i);
  const edges = choose(vertices, 2);
  const bundle = edges.map(() => 0);
  const degree = vertices.map(() => 0);
  const vertexPermutations = permutations(vertices);
  const classified = new Set();
  const labeledMenus = new Set();
  const allVertices = (1 << order) - 1;

  function catalog() {
    const portCounts = degree.map(d => 4 - d);
    // Check p(J) <= 2 + c(J) on every even set of cap vertices.
    for (let set = 1; set <= allVertices; set++) {
      if (cardinality(set) % 2) continue;
      const p = portCounts.reduce((sum, amount, v) => sum + (set >> v & 1) * amount, 0);
      const c = edges.reduce((sum, [a, b], e) => sum + (((set >> a) ^ (set >> b)) & 1) * bundle[e], 0);
      if (p > c + 2) return;
    }
    const encoding = bundle.join("");
    const adj = vertices.map(() => vertices.map(() => 0));
    edges.forEach(([a, b], i) => { adj[a][b] = adj[b][a] = bundle[i]; });
    if (vertexPermutations.some(p => edges.map(([a, b]) => adj[p[a]][p[b]]).join("") < encoding)) return;
    classified.add(encoding);

    const endpoint = portCounts.flatMap((count, v) => Array(count).fill(v));
    assert.equal(endpoint.length, 6);
    function internalMatchings(remaining) {
      if (!remaining) return [[]];
      const vertex = Math.log2(remaining & -remaining);
      return edges.flatMap(([a, b], e) => {
        const incident = (1 << a) | (1 << b);
        if (!bundle[e] || (a !== vertex && b !== vertex) || (remaining & incident) !== incident) return [];
        return internalMatchings(remaining ^ incident).map(rest => [e, ...rest]);
      });
    }
    const matchingByMask = masks.map(mask => {
      let occupied = 0;
      for (const p of ports) {
        if (!(mask >> p & 1)) continue;
        const bit = 1 << endpoint[p];
        if (occupied & bit) return [];
        occupied |= bit;
      }
      return internalMatchings(allVertices ^ occupied);
    });
    function feasible(state) {
      const lists = rowsOf(state).map(row => matchingByMask[row]).sort((a, b) => a.length - b.length);
      const capacities = bundle.map(amount => 2 * amount);
      function assign(row) {
        if (row === lists.length) return capacities.every(amount => amount === 0);
        for (const matching of lists[row]) {
          if (!matching.every(edge => capacities[edge] > 0)) continue;
          matching.forEach(edge => capacities[edge]--);
          const success = assign(row + 1);
          matching.forEach(edge => capacities[edge]++);
          if (success) return true;
        }
        return false;
      }
      return assign(0);
    }
    const feasibleStates = states.filter(feasible);
    for (const p of permutationsOfMasks) {
      let menu = 0n;
      for (const state of feasibleStates) {
        const lifted = state.map(mask => p[mask]).sort((a, b) => a - b);
        menu |= 1n << BigInt(stateIndex.get(lifted.join(",")));
      }
      labeledMenus.add(menu);
    }
  }

  function generate(index, remaining) {
    if (index === edges.length) {
      if (remaining === 0) catalog();
      return;
    }
    const [a, b] = edges[index];
    const limit = Math.min(4 - degree[a], 4 - degree[b], remaining);
    for (let k = 0; k <= limit; k++) {
      bundle[index] = k;
      degree[a] += k;
      degree[b] += k;
      generate(index + 1, remaining - k);
      degree[a] -= k;
      degree[b] -= k;
    }
  }

  generate(0, (4 * order - 6) / 2);
  return { labeledMenus, types: classified.size };
}

const knownPairings = new Map([[0, [[]]]]);
function pairings(mask) {
  if (knownPairings.has(mask)) return knownPairings.get(mask);
  const low = mask & -mask;
  const rest = mask ^ low;
  const result = ports.flatMap(p => {
    const next = 1 << p;
    if (!(next & rest)) return [];
    return pairings(rest ^ next).map(tail => [low | next, ...tail]);
  });
  knownPairings.set(mask, result);
  return result;
}

function exchangeCheck(menu, consistent) {
  for (let i = 0; i < states.length; i++) {
    if (!has(menu, i)) continue;
    const state = states[i];
    const rows = rowsOf(state);
    function after(first, ends, second = [], otherEnds = 0) {
      const changed = rows.map((mask, j) =>
        mask ^ (first.includes(j) ? ends : second.includes(j) ? otherEnds : 0));
      return has(menu, stateIndex.get(changed.filter(mask => cardinality(mask) > 1)
        .sort((a, b) => a - b).join(",")));
    }
    const groups = choose(rows.map((_, j) => j), 2).flatMap(pair => {
      const [a, b] = pair;
      if (a >= state.length || rows[a] === rows[b]) return [];
      const options = pairings(rows[a] ^ rows[b])
        .filter(paths => paths.every(path => after(pair, path)));
      return [{ pair, options }];
    }).sort((a, b) => a.options.length - b.options.length);
    const disjoint = (a, b) => a.every(slot => !b.includes(slot));
    const compatible = (a, pa, b, pb) => !disjoint(a, b) ||
      pa.every(path => pb.every(other => after(a, path, b, other)));

    assert(groups.every(group => group.options.length), "single-color-pair closure");
    if (consistent) {
      function assign(j, chosen) {
        if (j === groups.length) return true;
        const { pair, options } = groups[j];
        return options.some(paths => chosen.every((prior, k) =>
          compatible(pair, paths, groups[k].pair, prior)) && assign(j + 1, [...chosen, paths]));
      }
      assert(assign(0, []), "joint choice of pairings");
    } else {
      for (const [a, b] of choose(groups, 2)) {
        assert(a.options.some(pa => b.options.some(pb => compatible(a.pair, pa, b.pair, pb))),
          "two disjoint color-pair closure");
      }
    }
  }
}

const small = [capMenus(3), capMenus(5)];
assert.deepEqual(small.map(result => result.types), [3, 47]);
const capTables = new Set(small.flatMap(result => [...result.labeledMenus]));
assert.equal(capTables.size, 845);
assert(!capTables.has(0n));

const menuA = 0x3bf00000000000701f01a03d81ec06fc0bc000000000000000000n;
const menuB = 0x40256db3e351c02008649824c11c10104137c79f35a6f9fcf98en;
assert.equal(menuA & menuB, 0n);
assert.equal((menuA | menuB) >> 210n, 0n);
assert.deepEqual([cardinality(menuA), cardinality(menuB)], [45, 90]);
for (const cap of capTables) {
  assert(menuA & cap);
  assert(menuB & cap);
}
exchangeCheck(menuA, false);
exchangeCheck(menuB, false);

const triangle = states.reduce((menu, state, i) =>
  state.length === 2 && state.every(mask => [3, 12, 48].every(group => cardinality(mask & group) === 1))
    ? menu | (1n << BigInt(i)) : menu, 0n);
assert.equal(cardinality(triangle), 36);
assert(capTables.has(triangle));
const triangleComplement = ((1n << BigInt(states.length)) - 1n) ^ triangle;
assert.deepEqual([...capTables].filter(cap => (cap & triangleComplement) === 0n), [triangle]);
exchangeCheck(triangleComplement, true);
console.log("216 states; 3 and 47 cap types; 845 menus; 45/90 disjoint witnesses; triangle complement checked.");
