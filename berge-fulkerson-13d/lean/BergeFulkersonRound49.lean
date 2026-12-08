import Lean

namespace BergeFulkerson.Round49

private abbrev Edge := Nat × Nat

private def petersenEdges : List Edge :=
  [(0, 1), (1, 2), (2, 3), (3, 4), (0, 4),
   (5, 7), (7, 9), (6, 9), (6, 8), (5, 8),
   (0, 5), (1, 6), (2, 7), (3, 8), (4, 9)]

private def donor : List Edge :=
  [(1, 2), (7, 9), (3, 4), (5, 8), (0, 4), (4, 9), (6, 9)]

private def vertices : List Nat := List.range 10

private def degree (v : Nat) (edges : List Edge) : Nat :=
  (edges.filter fun (a, b) => a == v || b == v).length

private def hasDegrees (high : List Nat) (edges : List Edge) : Bool :=
  edges.all petersenEdges.contains &&
    vertices.all (fun v => degree v edges == if high.contains v then 3 else 1)

private def packs (slots : List (List Edge)) : Bool :=
  petersenEdges.all fun e => slots.flatten.count e == 1 + donor.count e

private def splitSlots : List (List Edge) :=
  [[(0, 1), (2, 3), (7, 9), (5, 8), (4, 9), (6, 9)],
   [(5, 7), (1, 2), (3, 8), (0, 4), (6, 9)],
   [(1, 6), (2, 7), (3, 4), (5, 8), (0, 4), (4, 9)],
   [(0, 5), (1, 2), (6, 8), (7, 9), (3, 4)]]

theorem splitTripleTable :
    hasDegrees [4, 9] donor = true ∧
    (([[9], [], [4], []].zip splitSlots).all fun (high, slot) =>
      hasDegrees high slot && decide slot.Nodup) = true ∧
    packs splitSlots = true := by
  decide

private def matchingB : List Edge := [(0, 1), (2, 7), (3, 4), (5, 8), (6, 9)]
private def matchingC : List Edge := [(0, 5), (1, 2), (3, 4), (6, 8), (7, 9)]
private def matchingE : List Edge := [(0, 4), (1, 2), (3, 8), (5, 7), (6, 9)]
private def matchingF : List Edge := [(0, 4), (1, 6), (2, 3), (5, 8), (7, 9)]

private def repeatedArmTable : List (List Edge × List (List Edge)) :=
  [(matchingC, [matchingB, matchingE, matchingF]),
   (matchingF, [matchingB, matchingC, matchingE]),
   (matchingB, [matchingC, matchingE, matchingF]),
   (matchingE, [matchingB, matchingC, matchingF])]

theorem sharedArmTable :
    (repeatedArmTable.all fun (extension, remaining) =>
      let tripleSlot := (4, 9) :: (4, 9) :: extension
      hasDegrees [4, 9] tripleSlot &&
        remaining.length == 3 &&
        remaining.all (hasDegrees []) &&
        packs (tripleSlot :: remaining)) = true := by
  decide

theorem uniqueTripleWithSixBoundaryEdges (single triple : Nat)
    (fourSlots : single + triple = 4) (edgeCapacity : single + 3 * triple = 6) :
    single = 3 ∧ triple = 1 := by
  omega

private def maskOrder : List Edge :=
  [(0, 1), (0, 5), (5, 7), (1, 2), (1, 6), (6, 8), (2, 3), (2, 7),
   (7, 9), (3, 4), (3, 8), (5, 8), (0, 4), (4, 9), (6, 9)]

private def normalizedEdge (a b : Nat) : Edge := (min a b, max a b)

private def cycleEdges (vs : List Nat) : List Edge :=
  (vs.zip (vs.drop 1 ++ vs.take 1)).map fun (u, v) => normalizedEdge u v

private def isDoubleCover (rows : List (List Edge)) : Bool :=
  rows.all (fun row => row.all petersenEdges.contains &&
    vertices.all (fun v => degree v row % 2 == 0)) &&
    petersenEdges.all (fun e => rows.flatten.count e == 2)

private def sixPentagons : List (List Nat) :=
  [[0, 1, 6, 8, 5], [5, 7, 2, 3, 8], [0, 1, 2, 3, 4],
   [0, 5, 7, 9, 4], [1, 2, 7, 9, 6], [6, 8, 3, 4, 9]]

theorem sixPentagonsGiveAValidDoubleCover :
    (sixPentagons.all fun row => row.length == 5 && decide row.Nodup) = true ∧
    isDoubleCover (sixPentagons.map cycleEdges) = true := by
  decide

private def decode (code : Nat) : List Edge :=
  (maskOrder.zipIdx.filter fun (_, i) => code.testBit i).map Prod.fst

private def representatives : List (Nat × Nat × List Nat) :=
  [(143, 12, [1144, 9152, 24341, 30754]), (2236, 10, [3147, 9152, 22310, 28689]),
   (1271, 15, [4681, 12036, 16792, 30754]), (5822, 20, [3147, 9152, 18724, 28689])]

theorem representativeDoubleCoverTable :
    (representatives.all fun (code, _, added) =>
      isDoubleCover ((code :: added).map decode)) = true ∧
    (representatives.map fun (code, _, _) => (decode code).length) = [5, 6, 8, 9] := by
  decide

private def kneserPairs : List Edge :=
  [(0, 2), (1, 3), (2, 4), (0, 3), (1, 4),
   (3, 4), (0, 4), (0, 1), (1, 2), (2, 3)]

private def disjoint (p q : Edge) : Bool :=
  p.1 != q.1 && p.1 != q.2 && p.2 != q.1 && p.2 != q.2

theorem petersenHasTheSpecifiedKneserModel :
    (vertices.all fun v => vertices.all fun w =>
      disjoint kneserPairs[v]! kneserPairs[w]! ==
        petersenEdges.contains (normalizedEdge v w)) = true := by
  decide

private def permutations : List (List Nat) :=
  ((List.range (5 ^ 5)).map fun n =>
    (List.range 5).map fun i => n / 5 ^ i % 5).filter fun p => decide p.Nodup

private def imageOfVertex (p : List Nat) (v : Nat) : Nat :=
  let (a, b) := kneserPairs[v]!
  (kneserPairs.findIdx? fun pair => pair == normalizedEdge p[a]! p[b]!).getD 10

private def orbitSize (code : Nat) : Nat :=
  let es := decode code
  ((permutations.map fun p =>
    let images := vertices.map (imageOfVertex p)
    let edges := es.map fun (u, v) => normalizedEdge images[u]! images[v]!
    (maskOrder.zipIdx).foldl (fun result (edge, i) =>
      if edges.contains edge then result + 2 ^ i else result) 0).eraseDups).length

theorem representativeOrbitSizes :
    (representatives.all fun (code, size, _) => orbitSize code == size) = true := by
  native_decide

theorem excessCrossingsOfTightOddShoreAreEven (excess halfSize degree interior : Int)
    (count : excess = 2 * (halfSize * degree) - 2 * interior) :
    excess % 2 = 0 := by
  omega

theorem cubicPeelingCannotHaveTripleWithThreeSingleDirections (a b c triple : Nat)
    (directions : 1 ≤ a ∧ 1 ≤ b ∧ 1 ≤ c) (total : a + b + c + triple = 3) :
    triple = 0 := by
  omega

theorem quarticLowVertexHasAtMostOneHeavyArm (a b c : Nat)
    (positive : 1 ≤ c) (total : a + b + c = 4)
    (heavy : 2 ≤ a ∧ 2 ≤ b) : False := by
  omega

theorem fiveNeighborhoodsCannotCoverUniformly (atVertex : Nat)
    (matrixResult : 2 * atVertex + 5 = 6) : False := by
  omega

end BergeFulkerson.Round49
