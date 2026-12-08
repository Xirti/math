// Exhaustive continuation of the connected 3/4 branch of Round 226.
// Every accepted graph must admit a safe matching, or have a witnessed
// nontrivial odd cut of capacity below seven.
const rootEdges = [];
for (let i = 0; i < 5; i++) rootEdges.push([i, (i + 1) % 5], [i + 5, (i + 2) % 5 + 5], [i, i + 5]);
const root = 0;
const arms = rootEdges.map(([a,b], i) => a === root || b === root ? i : -1).filter(i => i >= 0);
const insideArms = arms.slice(0, 2);
const low = arms[2];
const free = rootEdges.map((_, i) => i).filter(i => !arms.includes(i));
const seen = {bases:0, pairings:0, coreSafe:0, coreRejected:0, otherSafe:0, otherRejected:0, unresolved:0};
const selectedMode = Array(6).fill(0);
const templateCount = {twoArms:0, triangle:0};
const full = n => (1 << n) - 1;
const bit = x => 31 - Math.clz32(x & -x);

function matchings(n, edges, visit, initial = full(n)) {
  const incident = Array.from({length:n}, () => []);
  for (let i = 0; i < edges.length; i++) {
    const [a,b] = edges[i];
    incident[a].push([b,i]);
    incident[b].push([a,i]);
  }
  const row = [];
  function search(mask) {
    if (!mask) return visit(row);
    let choices;
    for (let todo = mask; todo; todo &= todo - 1) {
      const v = bit(todo);
      const use = incident[v].filter(([w]) => mask & (1 << w));
      if (!use.length) return false;
      if (!choices || use.length < choices.length) choices = use.map(([w,i]) => [v,w,i]);
      if (use.length === 1) break;
    }
    for (const [v,w,i] of choices) {
      row.push(i);
      const done = search(mask ^ (1 << v) ^ (1 << w));
      row.pop();
      if (done) return true;
    }
    return false;
  }
  return search(initial);
}
const rootRows = [];
matchings(10, rootEdges, row => { rootRows.push(new Set(row)); });
if (rootRows.length !== 6) throw Error('Unexpected Petersen matching count');

function classifier(n, edges) {
  const u = [], v = [], kind = [];
  const adjacency = Array.from({length:n}, () => []);
  const first = [];
  edges.forEach(([a,b,w], type) => {
    first[type] = u.length;
    for (let j = 0; j < w; j++) {
      const i = u.length;
      u.push(a);
      v.push(b);
      kind.push(type);
      adjacency[a].push(i);
      adjacency[b].push(i);
    }
  });
  const removed = new Uint8Array(u.length);
  const tree = new Uint8Array(u.length);
  const prev = new Int32Array(n);
  const sub = new Int32Array(n);
  const signature = new Int32Array(n);
  const label = new Int32Array(u.length);
  const order = new Int32Array(n);
  const bySig = new Map();
  const invalid = mask => {
    if ((mask & (mask - 1)) === 0) return false;
    const other = full(n) ^ mask;
    if ((other & (other - 1)) === 0) return false;
    let width = 0;
    for (let i = 0; i < u.length; i++) width += ((mask >>> u[i]) ^ (mask >>> v[i])) & 1;
    return width < 7;
  };
  return row => {
    removed.fill(0);
    for (const i of row) removed[first[i]] = 1;
    tree.fill(0);
    prev.fill(-2);
    signature.fill(0);
    label.fill(0);
    let next = 0, start = 0, bad = false;
    for (let r = 0; r < n; r++) {
      if (prev[r] !== -2) continue;
      order[next++] = r;
      prev[r] = -1;
      let comp = 0;
      for (let k = start; k < next; k++) {
        const a = order[k];
        sub[a] = 1 << a;
        comp |= 1 << a;
        for (const i of adjacency[a]) {
          if (removed[i]) continue;
          const b = u[i] ^ v[i] ^ a;
          if (prev[b] !== -2) continue;
          prev[b] = i;
          tree[i] = 1;
          order[next++] = b;
        }
      }
      if ((next - start) % 2) {
        if (invalid(comp)) return -1;
        bad = true;
      }
      let pos = 0;
      bySig.clear();
      for (let k = start; k < next; k++) {
        const a = order[k];
        for (const i of adjacency[a]) {
          if (a !== u[i] || removed[i] || tree[i]) continue;
          if (pos >= 31) throw Error('Fundamental cycle label overflow');
          const f = 1 << pos++;
          signature[a] ^= f;
          signature[v[i]] ^= f;
          bySig.set(f, [0, -1]);
        }
      }
      const accept = (code, parity, shore) => {
        if (code === 0) throw Error('Unexpected bridge in an even graph');
        let old = bySig.get(code);
        if (!old) {
          old = [-1, -1];
          bySig.set(code, old);
        }
        // Value in slot 0 or 1 is a shore with this cardinality parity.
        // On the first observation of a signature its only prior entry, if
        // any, is the non-tree edge, whose assigned shore is empty.
        const other = old[1 - parity];
        if (other !== -1) {
          if (invalid(shore ^ other)) return true;
          bad = true;
        }
        if (old[parity] === -1) old[parity] = shore;
        return false;
      };
      for (let k = next - 1; k > start; k--) {
        const a = order[k], i = prev[a], b = u[i] ^ v[i] ^ a;
        let parity = 0;
        for (let mask = sub[a]; mask; mask &= mask - 1) parity ^= 1;
        if (accept(signature[a], parity, sub[a])) return -1;
        signature[b] ^= signature[a];
        sub[b] |= sub[a];
      }
      start = next;
    }
    return bad ? 0 : 1;
  };
}

function permutations(a, k, visit) {
  if (k === a.length) return visit(a);
  for (let j = k; j < a.length; j++) {
    [a[k],a[j]] = [a[j],a[k]];
    permutations(a, k+1, visit);
    [a[k],a[j]] = [a[j],a[k]];
  }
}
function processBase(lengths, triangle) {
  let n = 10;
  const pEdges = [], projected = [], matchUnder = [], sLinks = [], tJoints = [];
  const count = Array(10).fill(0);
  const endpoints = [];
  const cutPorts = new Set();
  const active = [];
  if (triangle) {
    // 0 is the low-port corner. Each of the other corners uses a heavy
    // cut port. The two internal arms have odd lengths and the remaining
    // triangle edge (weight one in x) joins those corners.
    for (const arm of insideArms) {
      const chain = [0];
      for (let j = 0; j < 2 * lengths[arm]; j++) {
        sLinks.push(n);
        chain.push(n++);
      }
      chain.push(n++);
      endpoints.push(chain.at(-1));
      const opposite = insideArms.find(a => a !== arm);
      for (let j = 0; j+1 < chain.length; j++) {
        pEdges.push([chain[j], chain[j+1], 2]);
        projected.push(opposite);
        matchUnder.push(j % 2 === 0);
      }
    }
  }
  rootEdges.forEach(([a,b], i) => {
    const inside = arms.includes(i);
    if (inside && b === root) [a,b] = [b,a];
    const chain = [triangle && insideArms.includes(i) ? endpoints[insideArms.indexOf(i)] : a];
    const joints = triangle && inside ? 0 : lengths[i];
    for (let j = 0; j < 2 * joints; j++) {
      chain.push(n++);
      if (inside && j < 2 * lengths[i] - 1) sLinks.push(n - 1);
      if (!inside) tJoints.push(n - 1);
    }
    chain.push(b);
    if (inside) {
      cutPorts.add(b);
      if (lengths[i]) {
        if (!triangle) endpoints.push(chain.at(-2));
        count[b]++;
      }
    } else if (lengths[i]) {
      count[a]++;
      count[b]++;
    } else {
      active.push(pEdges.length);
    }
    for (let j = 0; j+1 < chain.length; j++) {
      const isJoint = j % 2 === 1;
      pEdges.push([chain[j], chain[j+1], lengths[i] ? 2 : 1]);
      projected.push(i);
      matchUnder.push(!isJoint);
    }
  });
  if (endpoints.length !== 2 || sLinks.length !== 6) throw Error('Bad shore');
  if (triangle) {
    projected.push(low);
    matchUnder.push(true);
  }
  pEdges.push([...endpoints, 1]);
  const residual = count.map(x => 2 - x);
  function choose(k) {
    if (k < active.length) {
      choose(k+1);
      const i = active[k], [a,b] = pEdges[i];
      if (residual[a] && residual[b]) {
        residual[a]--;
        residual[b]--;
        pEdges[i][2] = 2;
        choose(k+1);
        pEdges[i][2] = 1;
        residual[a]++;
        residual[b]++;
      }
      return;
    }
    const tLinks = [...tJoints];
    let unhit = 0;
    for (let v = 1; v < 10; v++) {
      const d = residual[v];
      if (d < 0 || d > 1 || (d && cutPorts.has(v))) return;
      if (d) tLinks.push(v);
      else if (!cutPorts.has(v)) unhit |= 1 << v;
    }
    if (tLinks.length !== 6) return;
    const modes = rootRows.map(row => projected.flatMap((i,j) => row.has(i) === matchUnder[j] ? [j] : []));
    const weights = new Int32Array(pEdges.length);
    for (let i = 0; i < modes.length; i++) {
      const high = !rootRows[i].has(low);
      for (const id of modes[i]) weights[id] += high ? 5 : 1;
    }
    if (pEdges.some(([, , w], i) => weights[i] > 8 * w)) return;
    const centralChoices = pEdges.filter(([, , w], i) => weights[i] + 6 <= 8 * w);
    if (!matchings(n, centralChoices, () => true, unhit)) return;
    seen.bases++;
    templateCount[triangle ? 'triangle' : 'twoArms']++;
    permutations(tLinks, 0, ends => {
      seen.pairings++;
      const graph = pEdges.concat(sLinks.map((a,i) => [a,ends[i],1]));
      const check = classifier(n, graph);
      for (let k = 0; k < modes.length; k++) {
        const status = check(modes[k]);
        if (status > 0) { seen.coreSafe++; selectedMode[k]++; return; }
        if (status < 0) { seen.coreRejected++; return; }
      }
      const found = matchings(n, graph, row => {
        const status = check(row);
        if (status > 0) seen.otherSafe++;
        if (status < 0) seen.otherRejected++;
        return status !== 0;
      });
      if (!found) {
        seen.unresolved++;
        if (seen.unresolved <= 5) console.log('Unresolved graph:', JSON.stringify(graph));
      }
    });
  }
  if (residual.some(x => x < 0)) return;
  choose(0);
}
const lengths = Array(15).fill(0);
function allocate(k, left, triangle) {
  if (k === free.length) {
    if (left === 0) processBase(lengths, triangle);
    return;
  }
  for (let j = 0; j <= left; j++) {
    lengths[free[k]] = j;
    allocate(k+1, left-j, triangle);
  }
  lengths[free[k]] = 0;
}
const limit = process.argv[2] === undefined ? 3 : Number(process.argv[2]);
for (let j = 0; j <= limit; j++) {
  for (const triangle of [false, true]) {
    const total = triangle ? 3 : 4;
    for (let a = triangle ? 0 : 1; a <= 3; a++) {
      lengths[insideArms[0]] = a;
      lengths[insideArms[1]] = total - a;
      allocate(0,j,triangle);
    }
  }
  console.log('Exterior joint pairs:', j, JSON.stringify({ ...seen, templateCount, selectedMode }));
}
if (seen.unresolved) process.exitCode = 1;
