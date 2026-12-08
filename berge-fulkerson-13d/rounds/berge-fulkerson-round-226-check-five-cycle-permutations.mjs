import assert from 'node:assert/strict';

// If a strict ten-vertex cubic graph has an unsafe matching, its
// complement consists of two pentagons. Strictness forces all five
// matching edges between these pentagons. Enumerate those bijections.
function* permutations(entries) {
  if (!entries.length) {
    yield [];
    return;
  }
  for (const [index, entry] of entries.entries()) {
    for (const rest of permutations(entries.filter((_, i) => i !== index))) {
      yield [entry, ...rest];
    }
  }
}

function verify(links) {
  const order = 10;
  const all = (1 << order) - 1;
  const edges = [];
  for (let i = 0; i < 5; i++) {
    edges.push([i, (i + 1) % 5], [5 + i, 5 + (i + 1) % 5], [i, 5 + links[i]]);
  }
  const adjacency = Array.from({ length: order }, () => []);
  for (const [index, [u, v]] of edges.entries()) {
    adjacency[u].push([v, index]);
    adjacency[v].push([u, index]);
  }

  function evenResidual(chosen) {
    let unseen = all;
    while (unseen) {
      let pending = unseen & -unseen;
      unseen ^= pending;
      let size = 0;
      while (pending) {
        const bit = pending & -pending;
        pending ^= bit;
        size++;
        const vertex = 31 - Math.clz32(bit);
        for (const [next, edge] of adjacency[vertex]) {
          const nextBit = 1 << next;
          if ((chosen & (1 << edge)) || !(unseen & nextBit)) continue;
          unseen ^= nextBit;
          pending |= nextBit;
        }
      }
      if (size % 2) return false;
    }
    return true;
  }

  let safe = 0;
  let unsafe = 0;
  function choose(remaining, chosen) {
    if (!remaining) {
      if (evenResidual(chosen)) safe++;
      else unsafe++;
      return;
    }
    const bit = remaining & -remaining;
    const vertex = 31 - Math.clz32(bit);
    for (const [next, edge] of adjacency[vertex]) {
      const nextBit = 1 << next;
      if (remaining & nextBit) choose(remaining ^ bit ^ nextBit, chosen | (1 << edge));
    }
  }
  choose(all, 0);
  if (safe) assert(unsafe <= 2);
  return `${safe}/${unsafe}`;
}

const counts = {};
for (const links of permutations([0, 1, 2, 3, 4])) {
  const result = verify(links);
  counts[result] = (counts[result] ?? 0) + 1;
}
assert.deepEqual(counts, { '10/1': 10, '8/1': 50, '6/2': 50, '0/6': 10 });
console.log(counts);
