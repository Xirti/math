import assert from 'node:assert/strict';
import { pathToFileURL } from 'node:url';

const order = 12;
const triangleSize = 3;
const full = (1 << order) - 1;

function population(mask) {
  let count = 0;
  for (; mask; mask &= mask - 1) count++;
  return count;
}

function hasWidthSix(adjacency) {
  let width = 0;
  let mask = 0;
  let size = 0;
  for (let step = 1; step < (1 << (order - 1)); step++) {
    const bit = step & -step;
    const vertex = 31 - Math.clz32(bit);
    const sign = (mask & bit) ? -1 : 1;
    width += sign * (4 - 2 * population(adjacency[vertex] & mask));
    size += sign;
    mask ^= bit;
    if (size >= 2 && size <= order - 2 && width < 6) return false;
  }
  return true;
}

function refinement(adjacency) {
  let keys = adjacency.map((mask, vertex) => {
    let triangleCount = 0;
    let fourCycleCount = 0;
    const commonCounts = [];
    for (let neighbor = 0; neighbor < order; neighbor++) {
      if (neighbor === vertex) continue;
      const common = population(mask & adjacency[neighbor]);
      commonCounts.push(common);
      if ((mask >>> neighbor) & 1) triangleCount += common;
      fourCycleCount += common * (common - 1) / 2;
    }
    return [triangleCount, fourCycleCount, commonCounts.sort().join('')].join(',');
  });
  let signature = '';

  function compress() {
    const sorted = Array.from(new Set(keys)).sort();
    const ranks = new Map(sorted.map((key, i) => [key, i]));
    signature += keys.slice().sort().join(';') + '/';
    return keys.map(key => ranks.get(key));
  }

  let colors = compress();
  for (let step = 0; step < 3; step++) {
    keys = adjacency.map((mask, vertex) => {
      const neighborhood = [];
      for (let options = mask; options; options &= options - 1) {
        neighborhood.push(colors[31 - Math.clz32(options & -options)]);
      }
      return colors[vertex] + ':' + neighborhood.sort((a, b) => a - b).join(',');
    });
    const next = compress();
    const stable = new Set(next).size === new Set(colors).size;
    colors = next;
    if (stable) break;
  }
  return { signature, colors };
}

// The refinement signature is only an invariant bucket. Within each
// bucket, an explicit adjacency-preserving bijection is required to
// remove a duplicate.
function areIsomorphic(a, b, colors, targetColors) {
  const targets = Array(order).fill(0);
  for (let v = 0; v < order; v++) targets[targetColors[v]] |= 1 << v;

  const images = Array(order).fill(-1);
  const firstOrder = Array.from({ length: order }, (_, v) => v).sort(
    (x, y) => population(targets[colors[x]]) - population(targets[colors[y]]),
  );
  let used = 0;

  function visit() {
    if (used === full) return true;
    let vertex = -1;
    let best = 0;
    let minSize = order + 1;
    for (const v of firstOrder) {
      if (images[v] >= 0) continue;
      let candidates = targets[colors[v]] & ~used;
      for (let u = 0; u < order; u++) {
        if (images[u] < 0) continue;
        const adjacent = (a[u] >>> v) & 1;
        candidates &= adjacent ? b[images[u]] : ~b[images[u]];
      }
      const size = population(candidates);
      if (!size) return false;
      if (size < minSize) {
        vertex = v;
        best = candidates;
        minSize = size;
        if (size === 1) break;
      }
    }

    assert(vertex >= 0);
    for (let candidates = best; candidates; candidates &= candidates - 1) {
      const bit = candidates & -candidates;
      images[vertex] = 31 - Math.clz32(bit);
      used ^= bit;
      if (visit()) return true;
      used ^= bit;
      images[vertex] = -1;
    }
    return false;
  }
  return visit();
}

export function triangleQuotients() {
  const profiles = [];
  const triangleDegrees = Array(triangleSize).fill(0);
  const stats = { profiles: 0, rooted: 0, widthSix: 0 };
  const buckets = new Map();
  const representatives = [];

  function save(adjacency) {
    const { signature, colors } = refinement(adjacency);
    if (!buckets.has(signature)) buckets.set(signature, []);
    const bucket = buckets.get(signature);
    if (bucket.some(other =>
      areIsomorphic(adjacency, other.adjacency, colors, other.colors),
    )) return;
    const copy = adjacency.slice();
    bucket.push({ adjacency: copy, colors });
    representatives.push(copy);
  }

  function completeProfile() {
    stats.profiles++;
    const adjacency = Array(order).fill(0);
    const remaining = Array(order).fill(0);
    const groups = new Map();
    function add(a, b) {
      adjacency[a] |= 1 << b;
      adjacency[b] |= 1 << a;
    }
    function remove(a, b) {
      adjacency[a] ^= 1 << b;
      adjacency[b] ^= 1 << a;
    }

    add(0, 1);
    add(0, 2);
    add(1, 2);
    for (const [i, profile] of profiles.entries()) {
      const vertex = i + triangleSize;
      for (let a = 0; a < triangleSize; a++) {
        if ((profile >>> a) & 1) add(a, vertex);
      }
      remaining[vertex] = 4 - population(profile);
      if (!groups.has(profile)) groups.set(profile, []);
      groups.get(profile).push(vertex);
    }

    // Each cell has the same neighbors among assigned vertices and
    // the same remaining degree. From the next assigned vertex,
    // only the number of neighbors in a cell matters: relabel the
    // cell to put all those neighbors first and then refine it.
    function complete(cells) {
      while (cells.length && !remaining[cells[0][0]]) cells = cells.slice(1);
      if (!cells.length) {
        stats.rooted++;
        if (!hasWidthSix(adjacency)) return;
        stats.widthSix++;
        save(adjacency);
        return;
      }

      let [cell, ...otherCells] = cells;
      const [first, ...same] = cell;
      if (same.length) otherCells = [same, ...otherCells];

      function pick(cellIndex, unmatched, refined) {
        if (cellIndex === otherCells.length) {
          if (!unmatched) complete(refined);
          return;
        }
        const group = otherCells[cellIndex];
        const maximum = remaining[group[0]] ? Math.min(unmatched, group.length) : 0;
        for (let take = 0; take <= maximum; take++) {
          const attached = group.slice(0, take);
          const omitted = group.slice(take);
          for (const b of attached) {
            add(first, b);
            remaining[first]--;
            remaining[b]--;
          }
          const next = refined.slice();
          if (attached.length) next.push(attached);
          if (omitted.length) next.push(omitted);
          pick(cellIndex + 1, unmatched - take, next);
          for (const b of attached) {
            remove(first, b);
            remaining[first]++;
            remaining[b]++;
          }
        }
      }
      pick(0, remaining[first], []);
    }
    complete(Array.from(groups.values()));
  }

  // A fixed triangle uses two old neighbors per vertex. Each vertex
  // of the triangle therefore has exactly two remaining incidences.
  function chooseProfiles(first) {
    if (profiles.length === order - triangleSize) {
      if (triangleDegrees.every(degree => degree === 2)) completeProfile();
      return;
    }

    for (let mask = first; mask < (1 << triangleSize); mask++) {
      for (let v = 0; v < triangleSize; v++) triangleDegrees[v] += (mask >>> v) & 1;
      if (triangleDegrees.every(degree => degree <= 2)) {
        profiles.push(mask);
        chooseProfiles(mask);
        profiles.pop();
      }
      for (let v = 0; v < triangleSize; v++) triangleDegrees[v] -= (mask >>> v) & 1;
    }
  }
  chooseProfiles(0);

  assert.deepEqual(stats, { profiles: 16, rooted: 335481, widthSix: 271492 });
  assert.equal(representatives.length, 1342);
  return { ...stats, representatives };
}

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
  const { representatives, ...stats } = triangleQuotients();
  console.log(JSON.stringify({ ...stats, quotients: representatives.length }, null, 2));
}
