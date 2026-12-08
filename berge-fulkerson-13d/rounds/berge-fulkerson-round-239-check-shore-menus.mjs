// Exhaustive finite certificate for round 239. Run with Node.js.
import assert from 'node:assert/strict';

const order = 7;
const full = (1 << order) - 1;
const triples = [];
for (let mask = 0; mask <= full; mask++) {
  let size = 0;
  for (let v = 0; v < order; v++) size += (mask >> v) & 1;
  if (size === 3) triples.push(mask);
}

function enumerateShore(portCapacity, maxTypes) {
  const weights = Array.from({ length: order }, () => Array(order).fill(0));
  const remaining = portCapacity.map(capacity => 5 - capacity);
  const counts = Array(maxTypes + 1).fill(0);
  const menus = Array.from({ length: maxTypes + 1 }, () => new Set());

  function hasMatching(mask) {
    if (mask === 0) return true;
    let u = 0;
    while ((mask & (1 << u)) === 0) u++;
    for (let v = u + 1; v < order; v++) {
      if ((mask & (1 << v)) === 0 || weights[u][v] === 0) continue;
      if (hasMatching(mask ^ (1 << u) ^ (1 << v))) return true;
    }
    return false;
  }

  function record(edgeTypes) {
    let required = 0;
    for (let u = 0; u < order; u++) {
      if (!hasMatching(full ^ (1 << u))) return;
      for (let v = u + 1; v < order; v++) {
        if (portCapacity[u] + portCapacity[v] + weights[u][v] > 5) {
          required |= (1 << u) | (1 << v);
        }
        for (let w = v + 1; w < order; w++) {
          if (weights[u][v] + weights[u][w] + weights[v][w] > 4) return;
        }
      }
    }
    let menu = 0n;
    for (const [index, triple] of triples.entries()) {
      if ((triple & required) !== required) continue;
      if (hasMatching(full ^ triple)) menu |= 1n << BigInt(index);
    }
    counts[edgeTypes]++;
    menus[edgeTypes].add(menu);
  }

  // Every upper triangular entry is assigned once, in row order.
  function enumerate(u, v, edgeTypes) {
    if (edgeTypes > maxTypes) return;
    if (u === order) {
      record(edgeTypes);
      return;
    }
    if (v === order) {
      if (remaining[u] === 0) enumerate(u + 1, u + 2, edgeTypes);
      return;
    }
    const maxWeight = Math.min(2, remaining[u], remaining[v]);
    for (let weight = 0; weight <= maxWeight; weight++) {
      if (remaining[u] - weight > 2 * (order - v - 1)) continue;
      weights[u][v] = weights[v][u] = weight;
      remaining[u] -= weight;
      remaining[v] -= weight;
      enumerate(u, v + 1, edgeTypes + Number(weight > 0));
      remaining[u] += weight;
      remaining[v] += weight;
    }
    weights[u][v] = weights[v][u] = 0;
  }

  enumerate(0, 1, 0);
  assert.ok(counts.slice(0, 7).every(count => count === 0));
  return { counts: counts.slice(7), menus };
}

const sameTwo = enumerateShore([2, 2, 1, 1, 1, 1, 1], 12);
const sameThree = enumerateShore([3, 1, 1, 1, 1, 1, 1], 11);
const shiftedTwo = enumerateShore([2, 1, 2, 1, 1, 1, 1], 11);
assert.deepEqual(sameTwo.counts, [120, 720, 4140, 9540, 7890, 2840]);
assert.deepEqual(sameThree.counts, [0, 360, 1440, 5400, 5400]);
assert.deepEqual(shiftedTwo.counts, sameTwo.counts.slice(0, 5));

function checkPairs(left, right, totalTypes, lastLeftSize, name) {
  let checked = 0;
  for (let first = 7; first <= lastLeftSize; first++) {
    const second = totalTypes - first;
    for (const a of left.menus[first]) {
      for (const b of right.menus[second]) {
        assert.notEqual(a & b, 0n, name + ': a pair of shores has no common admissible triple');
        checked++;
      }
    }
  }
  return checked;
}

const results = [
  checkPairs(sameTwo, sameTwo, 19, 9, 'Two doubled center labels'),
  checkPairs(sameThree, sameTwo, 18, 11, 'Extra edge shares a doubled-end port'),
  checkPairs(sameTwo, shiftedTwo, 18, 11, 'Extra edge avoids doubled-end ports'),
];
assert.deepEqual(results, [20791532, 8887680, 19066503]);
console.log(results);
