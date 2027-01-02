# Review dossier | Three colours suffice for prescribed degree parities in distance-hereditary graphs

**Private review edition · 2 January 2027 UTC · provisional working byline: KeSuu.** This is a companion to `three-colours-dh.pdf` and its self-contained source `three-colours-dh.tex`. The paper can be read without this file. The last section of this dossier contains the earlier proof program and both later verification programs in full.

## What exactly should a referee check?

1. **Feasibility is componentwise.** In a component, adding the prescribed monochromatic degrees counts every monochromatic edge twice. A globally even prescription is not enough: two isolated vertices each prescribed odd are a counterexample. In the all-odd case feasibility is exactly even order in each component. This is a partition into induced subgraphs, not a proper colouring.
2. **The labels are real colours.** The three labels are the nonzero vectors of the plane over the two-element field. Their determinant is one precisely for two different labels. After converting a same-colour prescription `ℓ` to the disagreement prescription `ε(v) = deg(v) + ℓ(v) (mod 2)`, the two unknown boundary vectors are the sum of active labels `T` and one external input `s`. Summing the local equations gives `det(T,s) = Σ ε`. Changing basis permutes real labels, making each feasible orbit available in full, not only up to an inconsistent child relabelling.
3. **Every required graph has an expression.** At the old vertex leaf, substitute two leaves: disjoint union retaining both boundaries is a false twin, complete boundary join retaining both is a true twin, and join retaining only the old leaf is a pendant extension. Higher operations retain or discard an entire participating active set. A non-singleton connected graph has a join as its root. The proof needs this direction of the graph characterization only.
4. **The uneven induction is deliberate.** For an odd target sum, both nonzero first-coordinate choices different from a fixed nonzero outside vector occur. For an even sum, two of three nonzero rank-one orbits occur; this alone does not force a colouring with zero external vector. At a disjoint union with even target sum the stronger alternative is the zero pair or both orbits `(0,a)`, `(a,a)`. Section 3 proves this for all ordered child parity combinations, including two individually odd children.
5. **Only joined roots are closed.** Join-retain-both is conjugated to union by `(T,s) ↦ (T,s+T)` at both children and the parent. Join-retain-first is conjugated by swapping coordinates at child one and the parent **only**. Its second child sees exactly `T₁`, not `s+T₁`. Undoing either change of coordinates supplies a pair with genuinely zero outside vector. The exact child equations allow restriction and concatenation of witnesses on disjoint vertex sets. There is no phantom root neighbour.
6. **Bounds, attribution and scope.** The complete tripartite cograph with part sizes two is the sharp example from Belmonte–Sau, not a new construction. Its nonempty odd induced subgraphs have exactly two vertices. On a class closed under adding pendants the all-odd and arbitrary-feasible-target upper bounds are equivalent by the leaf toggle explained at the end of the paper. The result is not a bound at arbitrary rank-width and does not settle the matching-cover problem that motivated the internal investigation.

## Priority and related primary sources

Literature scope frozen **2 January 2027 UTC**. The research record used exact and variant terms for odd induced partitions, feasible parity prescriptions, pendant/twin decompositions, split decomposition and rank-width one, and followed key reference lists. It found the following primary-source lineage, not a certification of global priority.

| Source | What it does and does not establish here |
| --- | --- |
| [Bandelt and Mulder, 1986](https://doi.org/10.1016/0095-8956(86)90043-2) | Pendant/twin structure of connected distance-hereditary graphs; the only outside structural input needed by the proof. |
| [Scott, 2001](https://doi.org/10.1007/s003730170028) | Ordinary odd-induced partitions exist on even-order connected graphs. General existence, without a constant three on this class, is not being claimed as new. |
| [Belmonte and Sau, 2020 preprint, §6](https://arxiv.org/abs/2002.06078); [Algorithmica, 2021](https://doi.org/10.1007/s00453-021-00830-x) | Prove the cograph bound and its sharpness, including the six-vertex example; explicitly ask for an upper bound on distance-hereditary graphs. A decision algorithm parameterised by palette and rank-width does not by itself give the desired existence bound. |
| [Gutin and Yeo, Theorem 11](https://arxiv.org/abs/2105.00254); [journal version](https://doi.org/10.1002/jgt.22841) | A prescribed-parity perfect forest provides an unrestricted number of induced parts; not the uniform bound three. |
| [Belmonte, Harutyunyan, Köhler and Melissinos, Figure 1](https://doi.org/10.1002/jgt.23200) | First online 6 November 2024; volume 108 (2025), pp. 722–744. Figure legend marks distance-hereditary graphs as open. This is historical evidence, not a verdict on everything published later. |
| [Belmonte, Bravo, Köhler and Müller, 18 July 2026](https://arxiv.org/abs/2607.16879) | Studies parity-constrained colouring complexity, including same-colour odd-degree requirements. Not a distance-hereditary three-colour bound. |
| [Hossain, Kumar, Tripathi and Baig, November 2026](https://arxiv.org/abs/2611.29332) | Concerns a **proper** colouring in which some neighbour colour has odd multiplicity; their bipartite distance-hereditary result is not about degrees inside one's own colour class. |
| [Xiaoyu Liu, 27 December 2026](https://arxiv.org/abs/2612.43623) | Uses the same feasible vertex prescriptions; studies general-graph extremal behaviour and bounds depending on graph order or palette. Not a uniform three-colour result on the distance-hereditary class. The general prescribed-parity formulation is not new here. |

**Open before submission:** an external graph theorist should check the proof and verify the literature/attribution against other contemporary work. No like-for-like public upper bound for the full distance-hereditary case was identified by the recorded search. Unindexed notes, theses, talks, other languages and post-cutoff papers may exist. A full forward-citation export was not available; neither discovery date nor first-publication priority follows from an electronic digest. An AI-assisted research process produced the preliminary argument, two separate internal proof reviews, testing and manuscript preparation. No external referee or formal proof checker certified it. KeSuu is the requested working byline, not an assertion of an unverified legal identity, institutional affiliation, or submission approval. The responsible human author should read and approve the argument, byline, contribution statement and any venue-specific AI disclosure.

## Earlier project proof and the relationship between the two arguments

An earlier project note, `CHORD-PARITY.md`, §4, already stated **the same three-colour theorem with arbitrary vertex prescriptions**, not only its all-odd special case. The preserved note has a filesystem modification timestamp of **1 January 2027, 04:09:57 UTC**. The accompanying `dh_profile.py` is timestamped **04:08:39 UTC** that day. These are internal file timestamps, not a public posting, a certified date of discovery or evidence of external priority. The note is the earliest full internal proof identified in the examined project records; the later five-orbit argument reconstructs the theorem in a different way. Their common starting point is the standard pendant/twin characterization; their actual boundary tables and target encodings differ.

The earlier computation tracks the total parity together with an 8-by-8 Boolean table: the three active colour-class sizes and the external same-colour parity contributions are each three-bit vectors. It starts from both possible labelled leaves and repeatedly closes under union and each boundary-join orientation until no new profile exists. Exhaustion therefore has **no cutoff on the number of vertices**. Replaying the original standard-library program produced exactly 65 reachable profiles, 52 reachable at connected expressions, and 44 even-target connected profiles; every one of these 44 has a zero-outside solution. This is a computational induction proving the theorem given the exact recurrence, rather than a finite graph census. The manuscript instead gives a proof without computation using three nonzero plane vectors and five orbits. The two internal review reports below concern this later argument. The small six-leaf test is a third, explicitly bounded, check and should not be confused with the earlier exhaustive closure.

**项目内顺序：** 2027 年 1 月 1 日的 65 态无阶数上限计算归纳已得到同一结论。英文稿呈现独立重建、无需运行程序的五轨道人读证明，不是项目首次得到这条定理；内部复核、历史文献和外部优先权是三个不同问题。复跑早期完整归纳只需执行附后的 `python dh_profile.py`，勿使用 `-O` 关闭断言。

## Verification and reproducibility

The proof is a finite-interface induction valid at all orders. The two runs below are checks, not a substitute for the proof. Each originally accompanied a separate internal review; both were rerun for this edition.

- **A: abstract algebra, Python standard library.** All nine invariant-compatible orbit relations and 243 ordered (operation, state, state) transitions passed, including the stronger union-root alternative and both coordinate-change identities. These are not 243 graph samples.
- **B: direct colour enumeration, Python and NumPy.** All ordered binary module expressions on at most six leaves were generated, deduplicating identical edge sets and active masks with the same ordered vertex positions. For each distinct pattern, each of the three-to-the-power-of-n label assignments and each of the four outside inputs was tested directly, without using the orbit recursion to generate solutions. All target vectors passed the stated tests. These counts are **not** unlabelled graph isomorphism classes.

| Leaves | Distinct boundary patterns | Connected patterns | Target vectors tested |
| ---: | ---: | ---: | ---: |
| 1 | 1 | 1 | 2 |
| 2 | 3 | 2 | 12 |
| 3 | 15 | 10 | 120 |
| 4 | 93 | 62 | 1,488 |
| 5 | 645 | 430 | 20,640 |
| 6 | 4,791 | 3,194 | 306,624 |
| **Total** | **5,548** | **3,699** | **328,886** |

To rerun, copy each Python block at the end into a file of the indicated name, using UTF-8 and LF endings. In an environment with Python 3.10+ and NumPy (edition tested with NumPy 2.3.5), run `python check-dh-three-label-orbits.py` and `python distance-hereditary-boundary-orbits-independent-stress.py` **without** the `-O` flag, so Python assertions remain enabled. To build the paper with a standard TeX Live distribution:

```sh
pdflatex -halt-on-error -no-shell-escape three-colours-dh.tex
pdflatex -halt-on-error -no-shell-escape three-colours-dh.tex
```

No bibliography service, internet connection, or other project file is needed to compile the source. The supplied PDF is five pages. Exact PDF bytes can vary between TeX installations and build metadata.

## Chain of evidence

SHA-256 identifies the exact bytes, not whether a proof is correct. The main paper ends with an explicit AI assistance statement identifying OpenAI’s GPT-6.2 Astra agents and their roles in mathematical exploration, developing the proof, separate internal reviews, computation and writing. The typeset PDF digest in the list below is for the direct compiler output. The private saved PDF delivered with this dossier also contains a Content Credentials metadata attachment; its exact bytes are 346,054 in length and hash to `7745c6324f4b5bbdba158025dc4620958bdff196962328d363a031233f878789`. A readback comparison verified identical five-page text and page renderings; only the PDF container differs. The first 4,681 bytes of the five-orbit proof note hash to `225939a6d3aa5b359064f2df66fed5ec829afe59cb7008083488766bb33f22e7`, the core examined in both audit reports. The first 6,226 hash to `859a043802ced3218cac0bea2c304110bff6dba951c216e70eec67a884524074`, the augmented version cited in the second review. Both prefixes were rechecked against the 6,994-byte preserved version. The audits concern these proof-note versions. The English manuscript rewrites the proof in full and is not the byte-for-byte document the two earlier reviews passed.

The source notes, full review reports, priority-search record and run output have been preserved separately under the filenames below. All three short programs are reproduced in full in this file; access to those research materials is not a prerequisite to reading the paper or running either check.

- **Typeset manuscript**: `three-colours-dh.pdf` (301,644 bytes)
  SHA-256: `10ab33ee2d16e60e326225221d5bcdcf699d7764cd08dd560764fda5c50d0fc5`
- **Standalone LaTeX source**: `three-colours-dh.tex` (17,514 bytes)
  SHA-256: `462c5622c314e8282e3811126169b9888f4428c25ed290b756176f2b1f40947b`
- **Full public-source comparison and search record**: `DH-ODD-INDUCED-PARTITION-SOURCE-LEDGER.md` (14,554 bytes)
  SHA-256: `f12483d8d96a7e4e6d61439bdb807cdccd3e229892b99732c4b87ad7841d3823`
- **Internal independent review A**: `DISTANCE-HEREDITARY-PARITY-LABELS-INDEPENDENT-AUDIT.md` (11,926 bytes)
  SHA-256: `5a26481fb8fa13d0502054df429e66b9a7905385140a928066f3c7bde19527de`
- **Internal counterexample-directed review B**: `DISTANCE-HEREDITARY-PRESCRIBED-PARITY-THREE-SECOND-INDEPENDENT-AUDIT.md` (14,769 bytes)
  SHA-256: `0762dcee3eb8981becff333858d49f6eea7d8c5cd1ba268db3d4f14597cff6b1`
- **Five-orbit reconstruction note with provenance additions**: `DISTANCE-HEREDITARY-PRESCRIBED-PARITY-THREE-TRUE-LABELS.md` (6,994 bytes)
  SHA-256: `aa4b58595b812e9e4d1e52e0854e3b9cd0d375205f555d1980d3e5f27236e7ac`
- **Verifier A**: `check-dh-three-label-orbits.py` (1,569 bytes)
  SHA-256: `699f7f3e6187198eea555aab24444e93ecf73abb010d4aedba35729cec11c7e5`
- **Verifier B**: `distance-hereditary-boundary-orbits-independent-stress.py` (2,663 bytes)
  SHA-256: `5d0df6da6fad256260e3128a20c8c48a0d346d9d1f3b2b1d40238956e73e3424`
- **Recorded combined verifier output**: `replay.txt` (668 bytes)
  SHA-256: `7ca2780ee161f58f018db166df44a3f69c3f7953b46474282fdad9d2689d9dab`

- **Earliest identified project proof, §4; whole preserved source-note digest**: `CHORD-PARITY.md` (13,241 bytes)
  SHA-256: `91497a4297e21ac615f1ba45581c1839cc4e914de6599128c9fa1e4b410019d9`
- **Earlier 65-profile closure; executable proof of its finite step**: `dh_profile.py` (1,862 bytes)
  SHA-256: `422f3683e35985031d7172e4917feedc88a26ffbbf73dfcb5edcdfe658a58463`
- **Replay of the 65-profile closure**: `replay-65-states.txt` (73 bytes)
  SHA-256: `6d1e964a06f95844fc04a2ab187369bb82d1318882a26856afd44d0be46b4097`

## Standalone verification code

### dh_profile.py (earlier exact closure)

```python
"""Exhaust the 3-colour prescribed internal-degree-parity profiles of
distance-hereditary labelled expressions. Python3, standard library only.
A colour is 0,1,2. A row is an 8-bit set of 3-bit active-parity vectors.
This is a finite inductive proof, not a census to a graph-size cutoff.
"""
from collections import deque

K = 3
V = range(1 << K)
def bits(x):
    return (t for t in V if x & (1 << t))
def leaf(b):
    return tuple(sum(1 << (1<<j) for j in range(K) if ((s>>j)&1) == b) for s in V)
def combine(L, R, retain_L, retain_R, join):
    result = []
    for s in V:
        row = 0
        for x in V:
            for y in V:
                ls = (s if retain_L else 0) ^ (y if join else 0)
                rs = (s if retain_R else 0) ^ (x if join else 0)
                if (L[ls] >> x)&1 and (R[rs] >> y)&1:
                    t = (x if retain_L else 0) ^ (y if retain_R else 0)
                    row |= 1 << t
        result.append(row)
    return tuple(result)
def main():
    lookup = {}
    states = []
    connected = set()
    def add(b, table, is_connected):
        key = (b,table)
        if key not in lookup:
            lookup[key] = len(states)
            states.append(key)
        if is_connected:
            connected.add(lookup[key])
            assert b or table[0], (b,table)
    for b in (0,1):
        add(b,leaf(b),True)
    i=0
    while i < len(states):
        b,L=states[i]
        for j in range(i+1):
            c,R=states[j]
            for l,r,z in ((1,1,0),(1,1,1),(1,0,1),(0,1,1)):
                add(b^c,combine(L,R,l,r,z),bool(z))
        i+=1
    print('reachable, may be connected, even-target connected, failing =',
          len(states),len(connected),sum(states[j][0]==0 for j in connected),
          sum(not states[j][0] and not states[j][1][0] for j in connected))
if __name__=='__main__':
    main()

```

### check-dh-three-label-orbits.py

```python
"""Red-team all abstract module states allowed by the stated parity invariant.
Only finite boundary-orbit algebra, not a census of graphs.
"""
from itertools import combinations,product
V=range(4)
O={}
for T,s in product(V,repeat=2):
    O[T,s]=('0' if not T and not s else 'A' if not T else 'B' if not s else 'C' if T==s else 'D')
EVEN=[frozenset(S)|frozenset(Z) for k in (2,3) for S in combinations('ABC',k) for Z in ((),('0',))]
STATES=EVEN+[frozenset('D')]

def step(op,P,Q):
    out=set()
    for s,T1,T2 in product(V,repeat=3):
        if op=='U':p=(T1,s);q=(T2,s);T=T1^T2
        elif op=='J':p=(T1,s^T2);q=(T2,s^T1);T=T1^T2
        elif op=='F':p=(T1,s^T2);q=(T2,T1);T=T1
        if O[p] in P and O[q] in Q:out.add(O[T,s])
    return frozenset(out)

def morph(P,op):
    f=lambda a,b: (a,a^b) if op=='J' else (b,a)
    return frozenset(O[f(T,s)] for T,s in product(V,repeat=2) if O[T,s] in P)

for P,Q in product(STATES,repeat=2):
    odd=('D' in P)^('D' in Q)
    for op in ('U','J','F'):
        R=step(op,P,Q)
        if odd:assert R==frozenset('D'),(op,P,Q,R)
        else:
            assert len(R&frozenset('ABC'))>=2 and 'D' not in R,(op,P,Q,R)
            if op=='U':assert '0' in R or frozenset('AC')<=R
            else:assert '0' in R or 'B' in R
        if op=='J': assert morph(R,'J')==step('U',morph(P,'J'),morph(Q,'J'))
        if op=='F': assert morph(R,'F')==step('U',morph(P,'F'),Q)
print('PASS', len(STATES),'abstract allowed states,',3*len(STATES)**2,'exact ordered transitions; U strengthened root invariant and both transform identities')
```

### distance-hereditary-boundary-orbits-independent-stress.py

```python
#!/usr/bin/env python3
"""Independent exhaustive stress of actual labels on small DH module expressions.
Enumerates every ordered U/J/F expression up to n, deduped by exact edge set and active boundary.
Directly computes feasible concrete (T,s) pairs for every epsilon, never uses source orbit recursions.
"""
import numpy as np
from itertools import product
from functools import lru_cache

@lru_cache(None)
def patterns(n):
    if n==1: return { ((),1) }
    out=set()
    for a in range(1,n):
        b=n-a
        for (E1,A1),(E2,A2) in product(patterns(a),patterns(b)):
            base=tuple(sorted(E1+tuple((i+a,j+a) for i,j in E2)))
            A2s=A2<<a
            inter=tuple((i,j+a) for i in range(a) if A1>>i&1 for j in range(b) if A2>>j&1)
            joint=tuple(sorted(base+inter))
            out.add((base,A1|A2s)) # U
            out.add((joint,A1|A2s)) # J
            out.add((joint,A1)) # F
    return out

def connected(n,E):
    R={0};changed=True
    while changed:
        before=len(R)
        for i,j in E:
            if i in R:R.add(j)
            if j in R:R.add(i)
        changed=len(R)!=before
    return len(R)==n

def check(n):
    labels=np.array(list(product((1,2,3),repeat=n)),dtype=np.uint8)
    target_count=0; connected_count=0
    even=np.array([i.bit_count()%2==0 for i in range(1<<n)])
    for E,A in patterns(n):
        internal=np.zeros(len(labels),dtype=np.uint16)
        for i,j in E:internal^=(labels[:,i]!=labels[:,j]).astype(np.uint16)*((1<<i)|(1<<j))
        active=[i for i in range(n) if A>>i&1]
        T=np.bitwise_xor.reduce(labels[:,active],axis=1).astype(np.uint16)
        exists=np.zeros((1<<n,4,4),dtype=bool)
        for s in range(4):
            eps=internal.copy()
            if s:
                for i in active:eps^=(labels[:,i]!=s).astype(np.uint16)*(1<<i)
            exists[eps,T,s]=True
        v0=exists[:,0,0]
        A_=exists[:,0,1:4];B=exists[:,1:4,0]
        C=exists[:,(1,2,3),(1,2,3)]
        D=exists[:,(1,1,2,2,3,3),(2,3,1,3,1,2)]
        for Q in (A_,B,C,D):assert np.all(Q.all(axis=1)==Q.any(axis=1)),(n,E,A,'orbit')
        A_=A_[:,0];B=B[:,0];C=C[:,0];D=D[:,0]
        assert np.all(D[~even]),(n,E,A,'odd without D')
        assert np.all((A_.astype(int)+B.astype(int)+C.astype(int))[even]>=2),(n,E,A,'even invariant')
        if connected(n,E):
            connected_count+=1
            assert np.all((v0|B)[even]),(n,E,A,'connected even root')
        target_count += 1<<n
    print(dict(n=n,actual_boundary_patterns=len(patterns(n)),connected_patterns=connected_count,target_vectors=target_count),flush=True)

if __name__=='__main__':
    for n in range(1,7):check(n)
```

