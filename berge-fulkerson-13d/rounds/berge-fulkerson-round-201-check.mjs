import assert from "node:assert/strict";

function verifyDegree(r) {
  const admitted = Array(4).fill(0);
  const maximumExtra = r - 3;

  function checkShape(pathLength, cycleSize, pairs, extraCount) {
    // One terminal path costs at least two units outside this component.
    // With no terminal path here, both paths charge their costs outside.
    const outsideCost = pathLength ? 2 : 4;
    const pathCost = pathLength ? pathLength - 1 : 0;
    const excessBudget = 8 - outsideCost - pathCost - cycleSize - 2 * extraCount;
    if (excessBudget < 0) return;

    const edges = [];
    let size = 0;
    function addComponent(order, close) {
      for (let i = size; i < size + order - 1; i++) edges.push([i, i + 1]);
      if (close) edges.push([size + order - 1, size]);
      size += order;
    }
    if (pathLength) addComponent(pathLength + 1, false);
    if (cycleSize) addComponent(cycleSize, true);
    for (let i = 0; i < pairs; i++) addComponent(2, false);
    const components = pairs + Number(pathLength > 0) + Number(cycleSize > 0);
    if (!size || components > extraCount + 1) return;

    const available = [];
    for (let a = 0; a < size; a++) {
      for (let b = a + 1; b < size; b++) {
        if (!edges.some(([u,v]) => (u===a && v===b) || (u===b && v===a))) {
          available.push([a,b]);
        }
      }
    }

    const attached = Array(size).fill(0);
    if (pathLength) attached[0] = attached[pathLength] = 1;
    const externalLimit = pathLength ? 2 : 4;
    const totalExternalLimit = pathLength ? 4 : 8;

    function checkSupport(extra) {
      const support = edges.concat(extra);
      const adjacency = Array.from({length:size}, () => []);
      for (const [i,[a,b]] of support.entries()) {
        adjacency[a].push([b,i]);
        adjacency[b].push([a,i]);
      }
      const seen = new Set([0]);
      for (const a of seen) for (const [b] of adjacency[a]) seen.add(b);
      if (seen.size !== size) return;

      const degree = adjacency.map(neighbours => neighbours.length);
      const minExtra = degree.map((degreeAt, v) =>
        Math.max(0, r - attached[v] - degreeAt - externalLimit));
      const maxExtra = degree.map((degreeAt, v) =>
        Math.min(maximumExtra, r - attached[v] - degreeAt));
      if (minExtra.some((lo,v) => lo > maxExtra[v])) return;

      const added = Array(size).fill(0);
      const pending = degree.slice();
      const weights = [];
      function cover(mask) {
        if (mask === 0) return true;
        const a = 31 - Math.clz32(mask & -mask);
        for (const [b,i] of adjacency[a]) {
          if ((mask >> b & 1) && (weights[i] > 0 || pathLength === 1 && i === 0)) {
            if (cover(mask ^ (1<<a) ^ (1<<b))) return true;
          }
        }
        return false;
      }

      function chooseWeights(at) {
        if (at === support.length) {
          const excess = added.reduce((sum,h) => sum + maximumExtra - h, 0);
          if (excess > excessBudget) return;
          const external = added.reduce((sum,h,v) => sum + r - attached[v] - degree[v] - h, 0);
          if (external > totalExternalLimit) return;

          admitted[extraCount]++;
          assert.ok(cover((1 << size) - 1),
            JSON.stringify({r,pathLength,cycleSize,pairs,support,weights,excess,external}));
          return;
        }
        const [a,b] = support[at];
        pending[a]--;
        pending[b]--;
        const lower = Math.max(0,
          minExtra[a] - added[a] - maximumExtra * pending[a],
          minExtra[b] - added[b] - maximumExtra * pending[b]);
        const upper = Math.min(maxExtra[a] - added[a], maxExtra[b] - added[b]);
        for (let h = lower; h <= upper; h++) {
          weights[at] = h;
          added[a] += h;
          added[b] += h;
          chooseWeights(at + 1);
          added[a] -= h;
          added[b] -= h;
        }
        pending[a]++;
        pending[b]++;
      }
      chooseWeights(0);
    }

    function chooseExtra(start, selected) {
      if (selected.length === extraCount) {
        checkSupport(selected);
        return;
      }
      for (let i = start; i <= available.length - (extraCount - selected.length); i++) {
        chooseExtra(i + 1, [...selected, available[i]]);
      }
    }
    chooseExtra(0, []);
  }

  for (const pathLength of [0,1,3,5,7]) {
    for (const cycleSize of [0,4,6]) {
      for (let extraCount = 0; extraCount <= 3; extraCount++) {
        for (let pairs = 0; pairs <= extraCount + 1; pairs++) {
          checkShape(pathLength, cycleSize, pairs, extraCount);
        }
      }
    }
  }
  return admitted;
}

const six = verifyDegree(6);
const seven = verifyDegree(7);
assert.equal(six.reduce((a,b) => a+b,0),491);
assert.equal(seven.reduce((a,b) => a+b,0),571);
console.log(JSON.stringify({degreeSix:six, degreeSeven:seven, allHaveAllowedPerfectMatchings:true}));
