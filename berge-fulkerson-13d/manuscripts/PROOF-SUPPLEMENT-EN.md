# Proof Supplement for Perfect Matching Double Covers

This supplement accompanies the [English paper](DOUBLE-COVERS-EN.md). Appendix A traces the prerequisites of Theorem A to their proofs and finite cases. Appendix B gives the coefficient classification for Theorem B. The proof records linked from Appendix A form part of the submission archive. The previously established results on cubic graphs and the other external inputs are cited where they enter.

## A. Prerequisites for the dimension theorem

Throughout Appendix A, the dimension is the linear dimension of the minimal perfect matching cone face after aggregating parallel coordinates. A counterexample is chosen first by common degree and then by order, unless a cited reduction minimizes within a specified degree. The contractions and matching removals in Section 2 of the paper preserve the relevant dimension upper bound. It is essential to apply the even-cut exclusions below to a minimum counterexample.

### A.1 Dimensions at most twelve

**Dimensions at most eleven.** The proof aggregates parallel edges, separates connected components, and contracts odd cuts tight at the integer point. A cubic counterexample then has simple bridgeless support on at most twenty vertices by (4.1). Brinkmann, Goedgebeur, Hägglund and Markström, Corollary 8.5, covers this case. The dimension-ten theorem is the base case for the eleven-dimensional calculation. For eleven dimensions, integer residuals and the count on a chosen odd cut exclude degrees five and higher. At degree four the possible maximum coefficients are \(1/2\) and \(2/3\). In the remaining sixteen-vertex case the chosen matching uses seven edges on a cut of capacity eight. Fix the seven labels used by this matching. The one extra unit gives eight endpoint cases. The checker lists the internal capacity patterns on both shores, tests common four-element choices, and tests single-matching removal on the residual candidates. The generation argument specifies which relabellings and cut filters preserve completeness. [Cubic graphs, Corollary 8.5](https://arxiv.org/pdf/1206.6690#page=26) · [Dimension ten](../rounds/berge-fulkerson-round-74.md) · [Dimension eleven and complete enumeration, §§2–6](../rounds/berge-fulkerson-round-89.md) · [Sixteen-vertex checker](../certificates/round89-sixteen.cjs)

**Dimension twelve.** The initial case split reduces the unresolved case to degree four and maximum coefficient \(1/2\). There are five terms of coefficient \(1/2\) in a selected decomposition. If \(I\) indexes those terms, the residual vector \(W=2x-\sum_{i\in I}\chi_{M_i}\) has degree three and minimal face dimension six or seven. In dimension seven, the counts on the five chosen odd cuts exclude both connected and disconnected auxiliary supports. In dimension six, the tight-cut decomposition has just one Petersen terminal. After suppressing eligible paths, at most one triangular expansion remains. The rank of the incidence data on the zero coordinates limits the coefficients in the reconstruction. [Initial case split, §§4–5](../rounds/berge-fulkerson-round-179.md) · [Dimension seven](../rounds/berge-fulkerson-round-186.md) · [Dimension six](../rounds/berge-fulkerson-round-187.md)

The final checker generates the residual templates, then lists their cut data, the allowable positions of the edges absent from \(W\), and the capacity assignments for the five half-coefficient matchings. The geometric reduction and the proof that the generators exhaust these options are part of the [finite reduction, §§1–4](../rounds/berge-fulkerson-round-188.md). The repaired [checker](../rounds/berge-fulkerson-round-188-check.mjs) requires 21 parameter groups and 1,198 residual templates. In every group, the counter \(\mathtt{potential}\) must be zero before the last full-graph odd-cut filter. This is the stronger condition used here.

### A.2 Degrees at most five in dimension thirteen

Degrees one and two have integral decompositions. A minimal cubic counterexample would have at most twenty-four vertices, covered by Corollary 8.5 above. At degree four the minimal counterexample reduces to a twelve-vertex simple four-regular quotient and a prescribed splitting of some of its vertices. The proof checks compatible Hamilton cycles or, for the remaining port assignments, directly checks that removing a matching leaves a bridgeless cubic graph. The quotient generator and the checks are linked from the proof. [Degree four, complete case split in §4](../rounds/berge-fulkerson-round-226.md)

At degree five the two-vertex four-edge cut is eliminated first. The possible maximum coefficients on the remaining support are \(1/2,2/3,3/4\). For \(3/4\), a reconstruction using the Petersen residual increases the maximum. For \(1/2\), the proof treats the connected residual and the disconnected residual separately. [Four-edge cut, §7](../rounds/berge-fulkerson-round-224.md) · [Coefficient cases, §5](../rounds/berge-fulkerson-round-226.md) · [The \(3/4\) case](../rounds/berge-fulkerson-round-227.md) · [The \(1/2\) case](../rounds/berge-fulkerson-round-233.md)

For \(2/3\), counting multiplicity-one edges forces at most fourteen vertices. A maximizing matching takes seven edges on a chosen odd cut, so both shores have exactly seven vertices. Its seven edges identify the vertex labels across the shores. The two shores must admit a common three-element subset of labels that a matching can leave unmatched internally. Such a subset gives a matching taking the three specified cut edges and reduces the remaining problem to eight vertices. The finite check lists symmetric \(7\times7\) integer capacity matrices satisfying the necessary degree and cut constraints. It records which three-element subsets are feasible on each shore. The common-subset test only depends on that set of subsets and on the number of internal simple edges. The three distributions of the additional cut capacity give 20,791,532, 8,887,680, and 19,066,503 pairs of these sets. Every pair has a nonempty intersection. [Fourteen-vertex reduction and completeness](../rounds/berge-fulkerson-round-239.md) · [Common-subset checker](../rounds/berge-fulkerson-round-239-check-shore-menus.mjs)

### A.3 A four-edge cut at two vertices

The precise statement needed in Sections 4.2 and 4.3 of the paper is this: if a minimum counterexample to Theorem A has degree \(r\in\{6,7\}\), no two-vertex set defines a cut of capacity four. For such a pair, its internal multiplicity would be \(r-2\), leaving two external incidences at each vertex. The proof retains the four cut-edge labels and closes the larger shore in different pairings. A lift or a removable matching then eliminates the counterexample.

For degree seven, the closure, support-rank conditions and exchanges lead to a chain of three parts. The terminal cases are two four-vertex ends with a missing external path, two such ends using all their paths, or a four-vertex end paired with a two-vertex end of the specified cut degree. The finite checks enumerate these cases with their labelled endpoints. The prior reduction of the possible ranks and ends is included in the archive. [Rank reduction](../rounds/berge-fulkerson-round-219.md) · [Mixed ends](../rounds/berge-fulkerson-round-220.md) · [Degree seven, §§2–4 and §6](../rounds/berge-fulkerson-round-221.md)

For degree six, the bipartite residual is handled by an integral decomposition. In the nonbipartite cases the dimension bound on the auxiliary graph and the dimensions contributed by its tight-cut pieces force a removable matching in the auxiliary graph. Section 11 shows how its possible uses of the marked edges either lift or force a removable matching at a smaller degree. Thus the exclusion holds without a separate assumption about the matching states available at the cut. [Bipartite case, §5](../rounds/berge-fulkerson-round-221.md) · [Degree six, §§5–7 and §§10–11](../rounds/berge-fulkerson-round-223.md)

## B. Coefficient classification for the cut theorem

Use the induction class of Section 5.1 of the paper and choose a counterexample with minimum common degree, then minimum order. We only consider \(r\ge7\). The simple support \(H\) has \(n\) vertices and \(m\) edges, minimum degree at least three, and \(m-n\le r+6\). Write \(x=\sum_{i=1}^k\lambda_i\chi_{M_i}\), with \(k\le D\le r+7\), and put \(y=\sum_i\chi_{M_i}-x\), \(d=k-r\). For each matching with coefficient \(t\), choose a cut as in Lemma 1 of the paper.

Two counts will be used repeatedly.

1. If \(d>3\), let \(U_y=|\{e:y_e=1\}|\). Then \(U_y\le 2(m-n)\). At a simple degree-three vertex at most two edges have \(y\)-weight one. At a vertex of simple degree \(p\ge4\) use \(p\le2(p-2)\). Sum \(2(p-2)\) over vertices and divide by two.
2. If \(F\) is a matching of edges with \(2\le y_e\le d-3\), then \(U_y+|F|\le 2(m-n)\). At each endpoint of \(F\) the degree bound in the first count can be reduced by one. At degree three, the other two edges cannot both have weight one. At degree four, the selected edge is not of weight one. At higher degrees use \(p<2(p-2)\). [Counting proof in its general form](../rounds/berge-fulkerson-round-121.md)

If \(d=7\), then \(k=r+7\) forces \(m-n=r+6\). The whole support has bicircular nullity \(r+6>6\), so the witness to membership in the induction class is an odd cut \(C_0=\delta(U)\) with \(\beta_G(U)\le6\). The inequality \(m-n\le r+\beta_G(U)\) in Section 5.1 is an equality. In particular, each simple edge on \(C_0\) has original multiplicity one.

### B.1 The coefficient \(3/4\)

Here \(q=3,h=4,d=7\). Each chosen cut has capacity nine in \(y\), exhausted by the nine edges taken by its maximizing matching \(M\). Each of its edges has \(y\)-weight one. Hence an edge occurs \(x_e+1\) times and \(x_e\in\{1,2,3\}\). Excluding \(M\), an edge of original multiplicity one is used in a term of coefficient \(1/4\). An edge of multiplicity two is used in two terms with coefficients in \([1/2,3/4]\), and an edge of multiplicity three is used in three terms of coefficient \(3/4\). All other terms take one cut edge, so the coefficient set is contained in \(\{1/4\}\cup[1/2,3/4]\).

Every matching takes an edge of \(C_0\), where the sum at each edge is one. A coefficient strictly between \(1/2\) and \(3/4\) would require a remaining sum strictly between \(1/4\) and \(1/2\), impossible with the available coefficients. Thus the coefficients are \(3/4,1/2,1/4\), in counts \(a,c,b\), respectively, with \(b\ge1\) because a coefficient \(3/4\) on \(C_0\) must be paired with \(1/4\).

On a maximizing matching's chosen cut, an edge of multiplicity one is paired with a \(1/4\) term. An edge of multiplicity two is paired with a \(1/2\) and a \(3/4\) term. Let \(j\) be the number of edges of multiplicity three. Counting the edges, their weights and the maximizing terms on the cut gives
\[
b+c+j=9,\qquad r=3+c+2j,\qquad a=1+c+3j.
\]
A \(y\)-weight-one edge of original multiplicity one, two, or three occurs in at most one, two, or four maximizing matchings, respectively. Counting the appearances on all chosen cuts therefore gives
\[
a(b+c/2+j/4)\le U_y\le2(r+6).
\]
Put \(s=r-3=c+2j\). We have \(4\le s\le16\) and \(j\ge\max(0,s-8)\). The inequality is equivalent to
\[
(1+s+j)(36-2s+j)\le8(s+9).
\]
Its left side increases with \(j\). For \(4\le s\le8\), at \(j=0\) the left minus the right side is \(-2s^2+26s-36\). For \(8\le s\le16\), at \(j=s-8\) the difference is \(-2s^2+55s-268\). Both quadratics are concave and positive at their respective endpoints. This gives a contradiction. [Earlier coefficient grouping](../rounds/berge-fulkerson-round-120.md)

### B.2 The coefficient \(2/3\) with residual degree at most six

Here \(q=2,h=3\) and \(d=5\) or \(6\). First, the coefficients are all \(1/3\) or \(2/3\). When \(d=5\), the cut of capacity seven in \(y\) consists of seven \(y\)-weight-one edges taken by \(M\). Original multiplicity one on such an edge requires one other term of coefficient \(1/3\), and original multiplicity two requires two other terms of coefficient \(2/3\). These groups exhaust the other terms. For \(d=6\), write \(B=12-r\) for the degree of \(2\sum_i\chi_{M_i}-3x\). Let \(b\) count coefficients \(1/3\), and erase from this new vector's representation the corresponding \(b\) terms of coefficient one. A nonempty residual fractional representation must have degree at least two and at least four terms. To see the latter, choose a vertex at which two of its distinct matchings differ. Each edge used at that vertex must have integer total weight, so at least two terms with noninteger coefficients are needed in each of at least two groups.

If the cut has eight edges of \(y\)-weight one, at least \(B-1\) of the original multiplicity-one edges on it are taken by \(M\), so \(b\ge B-1\). Otherwise the cut has seven edges and exactly one, say \(f\), has \(y_f=2\). Writing \(w=x_f\), the other six provide \(b\ge B-4+w\) and at least \(1+2(r-2-w)\) maximizing terms counting \(M\). For \(w\ge3\), the previous degree argument applies. If \(w=2\) and \(b=B-2\), four noninteger terms would leave at most \(2r-8\) maximizing terms, contrary to \(1+2(r-4)\). If \(w=1\), the two additional terms using \(f\) have coefficients positive and summing to \(1/3\). In the new vector they contribute three units, exhausting the residual degree \(B-b\le3\), in contradiction to the four-term minimum. This proves the coefficient claim. [Detailed coefficient proof](../rounds/berge-fulkerson-round-107.md)

Write \(A,T\) for the sums of the matching vectors of the two coefficient classes, of sizes \(a=2r-d\) and \(b=2d-r\). Then \(3x=2A+T\) and \(3y=A+2T\). An edge of \(y\)-weight one used by a maximizing matching belongs to one maximizing matching if its original multiplicity is one, and to three if its multiplicity is two. Charge these types one and \(1/3\), respectively, at every chosen cut where the maximizing matching uses the edge. The total charge is at most \(U_y\).

For \(d=5\), each chosen cut has \(10-r\) edges of original multiplicity one and \(r-3\) of multiplicity two. Thus \(3U_y\ge(2r-5)(27-2r)>6(r+6)\) for \(7\le r\le10\), a contradiction.

For \(d=6\), a cut with eight edges has \(12-r\) of original multiplicity one, at most one of which is outside the maximizing matching. A cut with seven edges has one edge \(f\) with \(y_f=2\), and \((A_f,T_f,x_f)\) is \((2,2,2),(4,1,3)\), or \((6,0,4)\). Among the other six edges, \(8-r+x_f\) have original multiplicity one. For \(7\le r\le9\), both cut types give \(3U_y\ge(2r-6)(26-2r)>6(r+6)\).

At \(r=10,11\), count separately the seven-edge cuts with the least feasible \(x_f\). At degree ten it is two, and the exceptional edges are in both \(1/3\) matchings and in at most two maximizing matchings each. At degree eleven the single \(1/3\) matching forces the minimum to be three. The exceptional edges are in that matching and in at most four maximizing matchings each. Take the exceptional edges as the matching \(F\) of count 2. If \(p\) maximizing matchings use these cuts, then
\[
\begin{aligned}
r=10:\quad U_y+|F|&\ge2p+(8/3)(14-p)+p/2\ge35>32,\\
r=11:\quad U_y+|F|&\ge2p+(7/3)(16-p)+p/4\ge36>34 .
\end{aligned}
\]
Both contradict count 2. For \(r=12\) every term has coefficient \(2/3\). Then \(3x=2\sum_i\chi_{M_i}\), so the integer cone point \(x/2\) has smaller degree and belongs to the induction class. Its support is unchanged and the odd-cut excesses halve. Doubling its double cover gives a decomposition of \(2x\). Higher \(r\) contradict \(b\ge0\). [Cut counts](../rounds/berge-fulkerson-round-121.md)


### B.3 The coefficient \(2/3\) with residual degree seven

Let \(W=2\sum_i\chi_{M_i}-3x\), an integer cone point of common degree \(B=14-r\). Its positive coefficients are \(2-3\lambda_i\in(0,2)\) at the nonmaximizing matchings. Hence \(r\le14\). If \(r=14\), then \(W=0\) and \(x/2\) gives the reduction of Section B.2.

For \(r=13\), the vector \(W\) has degree one and so is a matching vector. The decomposition has one term of coefficient \(1/3\) and nineteen of coefficient \(2/3\). On \(C_0\), each edge is used by one of the latter terms and by the \(1/3\) matching. The nineteen \(2/3\) terms each take one distinct edge on \(C_0\), and the \(1/3\) matching takes them all. Since \(n\le38\), these nineteen edges saturate all the vertices. Equality in the edge count makes the simple support cubic. After removing \(C_0\), both shores are unions of cycles. The endpoint of each cut edge belongs to the only odd component on its shore, because this edge is the sole crossing of some matching. Thus there is just one cycle on each shore. Each cycle has length nineteen and each cycle edge has original multiplicity six.

Let \(J\) be the sum of the two cycle vectors and \(M_0\) the matching taking every cut edge. Then \(x=\chi_{M_0}+6J\). In the two cyclic orders of labels there is a common subset \(T\) of size \(2v+1\), \(v\in\{1,2\}\), with all successive gaps odd in both orders. There is a matching \(P_T\) taking precisely the labels in \(T\). Let \(N_e\) take just label \(e\) for each \(e\notin T\). We have
\[
\chi_{P_T}+\sum_{e\notin T}\chi_{N_e}=\chi_{M_0}+(9-v)J.
\]
The crossing coordinates and the common degrees agree, and the weights on an odd cycle are uniquely determined by its vertex degrees. Assigning weight \(6/(9-v)\) to each term on the left and adding weight \(1-6/(9-v)\) to \(M_0\) gives a decomposition of \(x\) with a coefficient greater than \(2/3\). [Common odd-gap triple or quintuple](../rounds/berge-fulkerson-round-105.md)

For \(r=12\), \(W\) has degree two. If one of its coefficients exceeds one, every edge in the corresponding matching must have \(W\)-weight two. This makes \(W\) twice that matching and forces its coefficient to be two, contradicting \(\lambda_i>0\) for the corresponding original term. All original coefficients are therefore at least \(1/3\). On \(C_0\), a \(2/3\) term must be paired with a \(1/3\) term. If there is exactly one \(1/3\) term, its subtraction from \(W\) leaves a degree-one integer point expressed as a nontrivial convex combination of distinct matching vectors. If there are two such terms, they exhaust \(W\), leaving seventeen \(2/3\) terms in the original decomposition. Every edge on \(C_0\) then has one \(1/3\) term and one \(2/3\) term. Each of the seventeen \(2/3\) matchings crosses \(C_0\) an odd number of times. This makes its capacity odd, contrary to the parity of an odd cut in degree twelve. [The higher-degree cases](../rounds/berge-fulkerson-round-120.md)

It remains to consider \(7\le r\le11\). Let \(a\) be the number of maximizing matchings. On each edge \(e\) record
\[
(y_e,w_e,j_e)=\bigl(y_e,W_e,|\{i:\lambda_i=2/3,\ e\in M_i\}|\bigr).
\]
The original weight is \(2y_e-w_e\) and the total number of occurrences of \(e\) is \(3y_e-w_e\). The simple minimum degree implies \(1\le y_e\le5\). If \(w_e=0\), all terms at \(e\) are maximizing. If \(w_e>0\), the \(3y_e-w_e-j_e\) other terms contribute weights strictly between zero and two to \(w_e\). At a vertex the sum of the triples is \((7,B,a)\). At a chosen cut it is \((9,B,a+6)\), and the seven edges taken by its maximizing matching all have \(j_e>0\).

The first checker enumerates possible multisets of triples at vertices and cuts. It verifies nonnegative integral weights \(f(y,w,j)\) for the candidates that have a counting certificate. If for every feasible vertex multiset
\[
\sum_{e\ni v}j_ef(e)\le2L(\deg_H(v)-2)
\]
and the weight on each possible set of seven selected cut edges is at least \(Q\), then \(aQ\le2L(m-n)\). Indeed, each actual edge is charged at most \(j_e\) times over the chosen cuts. Sum the vertex inequalities and divide by two. The stored certificates violate the resulting upper bound for their candidates. The checker verifies 34 certificates over its full range and, for \(r\ge7\), leaves only \(r=7,\ a=3,4,5\) and \(r=8,\ a=5\). The possible multisets also obey the grouping constraints from the same nonmaximizing coefficients. In particular, each cut edge with \(w_e>0\) corresponds to a group of \(3y_e-w_e-j_e\) coefficients of sum \(w_e\). [Grouping constraints and certificate rule](../rounds/berge-fulkerson-round-121.md) · [First checker](../certificates/verify_round121.py)

Choose a linearly independent representation attaining \(t\) with the greatest number of maximizing terms. As in Section 4.3 of the paper, the chosen cuts let one retain these terms when removing dependencies. The second checker counts the coefficients \(2-3\lambda_i\) equal to, above, and below one in each group. It uses the constraints on their total and checks the fractional parts of \(3\lambda_i\). The following two reductions explain the filters on the resulting data.

Let \(I=\{i:3\lambda_i\notin\mathbb Z\}\), write \(\rho_i\) for the fractional part, and set \(P=\sum_{i\in I}\rho_i\chi_{M_i}\), \(Q=\sum_{i\in I}(1-\rho_i)\chi_{M_i}\). These are nonnegative integer cone points. If \(I\ne\varnothing\), both have common degree at least two: degree one would give a nontrivial convex decomposition of a matching vector. If either has degree two, their common support consists of independent edges and even cycles. Let \(K=\sum_{i\in I}3\lambda_i\), an integer. If \(K\ge3\), each component of the original scaled fractional part can supply two copies of a matching, by taking the heavier alternating matching when needed. This adds a new maximizing matching to the unscaled representation. It is distinct from the old ones by the chosen cuts. If \(K=2\), replace the fractional terms by two terms of coefficient \(1/3\). There were at least four fractional terms, since \(d(P),d(Q)\ge2\) and their sum is \(|I|\). After removing dependencies and keeping the old maximizing terms, the resulting representation has \(k\le r+6\), contradicting Section B.2.

In the remaining cases, the checker gives six fractional terms, \(d(P)=d(Q)=3\), and a triple of fractional parts with sum one or two. Join two of the six indices whenever their terms occur on the same edge at a simple degree-three vertex of the common support. At such a vertex every incident edge has weight one in \(P\) and in \(Q\). Each is used by exactly two terms with complementary fractional parts. The resulting graph on the indices has a perfect matching if any degree-three vertex exists. An odd cycle would force all fractional parts in its component to equal \(1/2\). Its component has even order and hence at least four vertices. If it has four, the other two parts are complementary by the perfect matching. If it has six, all parts are \(1/2\). In either case every triple sums strictly between one and two, a contradiction. Thus the graph on the indices is bipartite. Choosing one part in each component gives exactly three indices, since it chooses one endpoint from each edge of any of its perfect matchings. Their matching vectors sum to \(P\) and to \(Q\) on all edges incident with degree-three vertices. The equality propagates along degree-two paths.

The scaled fractional part equals \(Q+2P-N\), where \(N\) is zero or the matching vector of the one exceptional coefficient \(3\lambda_i<1\). If \(N\ne0\), choose the bipartition part containing its index in that component. On each component of the support containing a degree-three vertex, \(Q+2P-N\) then contains two copies of a perfect matching, or three if \(N=0\). An isolated edge or even cycle also permits the required subtraction because its original weights in \(P,Q\) are at least one on the support, and \(N\) subtracts at most one. If there is no degree-three vertex, this componentwise argument applies everywhere. Joining the component choices yields a new maximum coefficient \(2/3\), or exceeds \(t\) when \(N=0\).

The second checker leaves a single all-integral coefficient profile, at \(r=5\), which is outside the range of this appendix. This completes the exclusion. [Proof of the reconstruction and the group filters](../rounds/berge-fulkerson-round-122.md) · [Second checker](../certificates/verify_round122.py)

## C. Reproduction

The submission's [file index](../README.md) and [proof and computation map](../PROOF-MAP.md) give the layout of the archive, the verification commands, and the expected outcomes. The direct finite checks include the sixteen-vertex enumeration for dimension eleven, the 21 parameter groups for dimension twelve, the three pairs-of-shores counts for degree five, and the two integer checks in Section B.3. Additional programs are supplied with the proofs of the prerequisites in Sections A.2 and A.3.

The Lean files certify arithmetic, local reconstruction, and specified finite claims. The global graph-theoretic reductions and the completeness of the enumerations are given in the written proofs. [Maximum coefficients](../lean/BergeFulkersonRound87.lean) · [Odd-cut counts](../lean/BergeFulkersonRound121.lean) · [Fractional residuals](../lean/BergeFulkersonRound122.lean) · [Degree five](../lean/BergeFulkersonRound239.lean) · [Degree six](../lean/BergeFulkersonRound240.lean) · [Degree seven](../lean/BergeFulkersonRound241.lean)
