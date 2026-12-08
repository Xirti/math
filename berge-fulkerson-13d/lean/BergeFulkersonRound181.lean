import Lean

namespace BergeFulkersonRound181

theorem privateShoreSeparation (h first second difference : Nat)
    (center : first = 2 * h + 1) (other : second = 1)
    (cutDifference : first ≤ second + difference) :
    2 * h ≤ difference := by omega

theorem triangleExpansionPortBudget (triangles triples crossing : Nat)
    (outside : 6 ≤ crossing)
    (highVertices : crossing + 2 * (triangles + triples) ≤ 12) :
    triangles + triples ≤ 3 := by omega

theorem outsideCycleBranches (triangles pairs triples : Nat)
    (cycleLength : 2 ≤ pairs) (size : triangles + pairs + triples = 3) :
    (triangles = 1 ∧ pairs = 2 ∧ triples = 0) ∨
      (triangles = 0 ∧ pairs = 2 ∧ triples = 1) ∨
      (triangles = 0 ∧ pairs = 3 ∧ triples = 0) := by
  omega

theorem twoPairsOfConflictingPorts
    (first second other remaining : Nat)
    (firstConflict : first ≤ 1) (secondConflict : second ≤ 1)
    (others : other ≤ 2) (count : remaining = first + second + other) :
    remaining ≤ 4 := by
  omega

theorem lowRankExcludesLargeTerminal (root child labels spare dimension : Nat)
    (petersen : root ≥ 6) (largeTerminal : child ≥ 5) (interface : labels ≤ 3)
    (dimensionIdentity : dimension + labels = root + child + spare) :
    dimension ≥ 8 := by omega

theorem parityFactorComplementDegree (r c d gamma q t : Nat)
    (whole : c + gamma = r) (oldRegular : c + 2 * d + 1 = r)
    (chosen : q = 2 * d) (complement : t + q = gamma) :
    t = 1 := by omega

private abbrev Edge := Nat × Nat
private abbrev WeightedEdge := Nat × Nat × Nat

private def residue : List WeightedEdge :=
  [(5, 7, 1), (0, 5, 1), (1, 2, 1), (6, 8, 1), (1, 6, 1), (2, 3, 1), (7, 9, 1), (2, 7, 1), (3, 4, 1), (5, 8, 1), (3, 8, 1), (0, 4, 1), (6, 9, 1), (4, 9, 1), (0, 10, 1), (10, 11, 2), (1, 11, 1)]

private def host : List WeightedEdge :=
  [(5, 7, 1), (0, 5, 1), (1, 2, 1), (6, 8, 1), (1, 6, 1), (2, 3, 1), (7, 9, 1), (2, 7, 1), (3, 4, 1), (5, 8, 1), (3, 8, 1), (0, 4, 1), (6, 9, 1), (4, 9, 2), (0, 10, 1), (10, 11, 1), (1, 11, 1), (1, 10, 1), (2, 10, 1), (0, 11, 1), (3, 11, 1), (5, 6, 1), (7, 8, 1)]

private def halfRows : List (List Edge) :=
  [[(5, 7), (0, 4), (1, 11), (2, 10), (3, 8), (6, 9)],
   [(0, 5), (1, 10), (2, 7), (3, 11), (4, 9), (6, 8)],
   [(1, 2), (0, 10), (3, 11), (4, 9), (5, 6), (7, 8)],
   [(1, 6), (0, 11), (2, 10), (3, 4), (5, 8), (7, 9)],
   [(2, 3), (0, 11), (1, 10), (4, 9), (5, 6), (7, 8)]]

private def quarterRows : List (List Edge) :=
  [[(5, 7), (0, 4), (1, 2), (3, 8), (6, 9), (10, 11)],
   [(5, 7), (0, 10), (1, 11), (2, 3), (4, 9), (6, 8)],
   [(0, 5), (1, 2), (3, 4), (6, 8), (7, 9), (10, 11)],
   [(0, 5), (1, 6), (2, 7), (3, 8), (4, 9), (10, 11)],
   [(1, 6), (0, 4), (2, 3), (5, 8), (7, 9), (10, 11)],
   [(2, 7), (0, 10), (1, 11), (3, 4), (5, 8), (6, 9)]]

private def safeRow : List Edge := [(0, 4), (1, 2), (3, 8), (5, 6), (7, 9), (10, 11)]

private def edgeType (e : WeightedEdge) : Edge := (e.1, e.2.1)
private def weight (es : List WeightedEdge) (e : Edge) : Nat :=
  ((es.filter fun a => edgeType a == e).map fun a => a.2.2).sum

private def vertices : List Nat := List.range 12
private def types : List Edge :=
  vertices.flatMap fun a => (vertices.filter (a < ·)).map fun b => (a,b)

private def allCuts : List Nat := List.range 4096
private def inShore (mask v : Nat) : Bool := mask.testBit v
private def crosses (mask : Nat) (e : Edge) : Bool :=
  inShore mask e.1 != inShore mask e.2
private def order (mask : Nat) : Nat := (vertices.filter (inShore mask)).length

private def cutWeight (es : List WeightedEdge) (mask : Nat) : Nat :=
  ((es.filter fun e => crosses mask (edgeType e)).map fun e => e.2.2).sum

private def degreeAt (es : List WeightedEdge) (v : Nat) : Nat :=
  ((es.filter fun e => e.1 == v || e.2.1 == v).map fun e => e.2.2).sum

private def perfect (row : List Edge) : Bool :=
  row.length == 6 &&
  vertices.all (fun v => (row.filter (fun e => e.1 == v || e.2 == v)).length == 1)

private def rowLoad (rows : List (List Edge)) (e : Edge) : Nat :=
  (rows.filter fun row => row.contains e).length

theorem witnessRegularDegrees :
    vertices.all (fun v => degreeAt host v == 4 && degreeAt residue v == 3) = true ∧
    host.length = 23 ∧ (host.map edgeType).Nodup ∧
    [(5,7), (7,9), (6,9), (6,8), (5,8)].all ((host.map edgeType).contains ·) = true := by
  native_decide

set_option maxRecDepth 16384 in
theorem witnessCutConditions :
    allCuts.all (fun s =>
      (order s < 3 || 9 < order s || 6 ≤ cutWeight host s) &&
      (order s % 2 == 0 || 3 ≤ cutWeight residue s)) = true := by
  native_decide

theorem witnessNoHeavyFourCycle :
    (host.filter fun e => 2 ≤ e.2.2) = [(4,9,2)] ∧
    vertices.all (fun u => vertices.all (fun v =>
      !(u != v && u != 4 && u != 9 && v != 4 && v != 9 &&
        0 < weight host (min 4 u, max 4 u) &&
        0 < weight host (min u v, max u v) &&
        0 < weight host (min v 9, max v 9)))) = true := by
  native_decide

theorem witnessElevenRows :
    halfRows.length = 5 ∧ quarterRows.length = 6 ∧ (halfRows ++ quarterRows).Nodup ∧
    (halfRows ++ quarterRows).all perfect = true ∧
    types.all (fun e => rowLoad halfRows e + weight residue e == 2 * weight host e &&
      rowLoad quarterRows e == 2 * weight residue e) = true := by
  native_decide

private def parityComplement : List WeightedEdge :=
  host.filterMap fun e =>
    let remaining := e.2.2 - (weight residue (edgeType e) % 2)
    if remaining = 0 then none else some (e.1,e.2.1,remaining)

theorem witnessTwoForcedNeighbours :
    (parityComplement.filter fun e => e.1 == 1 || e.2.1 == 1) = [(1,10,1)] ∧
    (parityComplement.filter fun e => e.1 == 2 || e.2.1 == 2) = [(2,10,1)] := by
  native_decide

set_option maxRecDepth 16384 in
theorem witnessSafeDifferentSupport :
    perfect safeRow = true ∧ safeRow.all (fun e => 0 < weight host e) = true ∧
    allCuts.all (fun s =>
      order s % 2 == 0 || 3 + (safeRow.filter (crosses s)).length ≤ cutWeight host s) = true := by
  native_decide

set_option maxRecDepth 16384 in
theorem witnessLacksPrivateCuts :
    allCuts.all (fun s =>
      cutWeight host s != 6 || cutWeight residue s != 3 ||
      !(halfRows.any fun row => (row.filter (crosses s)).length == 5)) = true := by
  native_decide

end BergeFulkersonRound181
