import Lean

namespace BergeFulkerson.Round53

private abbrev Edge := Nat × Nat

private def petersenEdges : List Edge :=
  [(0, 1), (0, 5), (5, 7), (1, 2), (1, 6), (6, 8), (2, 3), (2, 7),
   (7, 9), (3, 4), (3, 8), (5, 8), (0, 4), (4, 9), (6, 9)]

private def degree (edges : List Edge) (v : Nat) : Nat :=
  (edges.filter fun (a, b) => a == v || b == v).length

private def selected (mask : Nat) : List Edge :=
  (petersenEdges.zipIdx.filter (fun (_, i) => mask.testBit i)).map Prod.fst

private def evenSubgraph (mask : Nat) : Bool :=
  (List.range 10).all fun v => degree (selected mask) v % 2 == 0

private def matching (mask : Nat) : Bool :=
  (List.range 10).all fun v => degree (selected mask) v == 1

private def exactCoverage (rows : List Nat) (t : Nat) : Bool :=
  rows.all (· < 2 ^ 15) &&
    (List.range 15).all fun i => (rows.filter fun m => m.testBit i).length == t

private def badDonorPentagons : List Nat := [2099, 3268, 4681, 12550, 16792, 26144]

private def vertexMask (mask : Nat) : Nat :=
  ((List.range 10).filter fun v => 0 < degree (selected mask) v).foldl
    (fun acc v => acc + 2 ^ v) 0

theorem sixLockedPentagonsDoubleCover :
    (badDonorPentagons.length == 6 &&
     badDonorPentagons.all (fun mask => evenSubgraph mask && (selected mask).length == 5) &&
     exactCoverage badDonorPentagons 2 &&
     badDonorPentagons.eraseDups.length == 6 &&
     badDonorPentagons.all (fun a => badDonorPentagons.all fun b =>
       (vertexMask a ||| vertexMask b) != 1023)) = true := by
  native_decide

private def mainCover : List Nat :=
  [6778, 9152, 10039, 13694, 18859, 23405, 24474, 26287, 31957, 31957]

theorem mainCoverSuppliesTenSlots :
    (mainCover.length == 10 && mainCover.all evenSubgraph && exactCoverage mainCover 6) =
      true := by
  native_decide

private def moduleCover : List Nat := [143, 1144, 9152, 24341, 30754]

theorem moduleCoverSuppliesFiveSlots :
    (moduleCover.length == 5 && moduleCover.all evenSubgraph && exactCoverage moduleCover 2) =
      true := by
  native_decide

private def petersenMatchings : List Nat := [810, 6480, 8293, 9362, 19073, 21516]

theorem petersenMatchingCatalogue :
    ((List.range (2 ^ 15)).filter matching) = petersenMatchings := by
  native_decide

theorem catalogueGivesDoubleCoverAndObstructions :
    (exactCoverage petersenMatchings 2 &&
      petersenMatchings.all (fun a =>
        (selected a).length == 5 && ((selected (a &&& 143)).length % 2 == 0) &&
          petersenMatchings.all fun b => (a &&& b) != 0)) = true := by
  native_decide

theorem internalParityForPadding (vertices inside boundary : Nat)
    (odd : vertices % 2 = 1) (degrees : 2 * inside + boundary = 10 * vertices)
    (hboundary : boundary = 18) : inside % 2 = 0 := by
  omega

theorem attachmentCopyBudget (r : Nat) (hr : 3 ≤ r) :
    2 + (2 * r - 4) = 2 * (r - 1) := by
  omega

theorem chainSlotCount (n : Nat) :
    5 * (2 * n + 1) + 2 = 2 * (5 * n + 5) - 3 := by
  omega

private def repeatedPairs : List Edge := [(0, 1), (2, 3), (4, 5), (6, 7), (8, 9)]
private def pathMiddle : List Edge := [(1, 2), (3, 4), (5, 6), (7, 8)]
private def donorInside : List Edge := [(0, 4), (1, 8), (3, 9), (5, 6)]
private def donorClosed : List Edge := donorInside ++ [(2, 7)]

private def sameMultiset (a b : List Edge) : Bool :=
  (a ++ b).all fun e => a.count e == b.count e

private def pentadWithCoincidence : List (List Edge) :=
  [repeatedPairs, repeatedPairs, [(0, 9), (2, 7), (1, 8), (3, 4), (5, 6)],
    [(0, 4), (1, 2), (3, 9), (5, 6), (7, 8)], donorClosed]

private def pentadWithoutCoincidence : List (List Edge) :=
  [repeatedPairs, repeatedPairs, pathMiddle ++ [(0, 9)], donorClosed, donorClosed]

private def localPool : List Edge :=
  repeatedPairs ++ repeatedPairs ++ pathMiddle ++ [(0, 9)] ++ donorClosed ++ donorClosed

private def works (slots : List (List Edge)) : Bool :=
  slots.length == 5 &&
    slots.all (fun es => (List.range 10).all fun v => degree es v == 1) &&
    sameMultiset slots.flatten localPool &&
    (slots.filter fun es => es.contains (2, 7)).length == 2 &&
    (slots.filter fun es => es.contains (0, 9)).length == 1

theorem localPalettesCanOverlapOrStaySeparate :
    (works pentadWithCoincidence && works pentadWithoutCoincidence &&
      (pentadWithCoincidence.any fun es => es.contains (0, 9) && es.contains (2, 7)) &&
      !(pentadWithoutCoincidence.any fun es => es.contains (0, 9) && es.contains (2, 7))) =
      true := by
  native_decide

private def cycleEdges (vertices : List Nat) : List Edge :=
  (vertices.zip (vertices.drop 1 ++ vertices.take 1)).map fun (a, b) =>
    (min a b, max a b)

private def localOddEdges : List Edge :=
  cycleEdges ([0] ++ (List.range 30).map (· + 3) ++ [1, 2]) ++ cycleEdges [10, 20, 30]

private def fourPaddingCycles : List (List Nat) :=
  [[20] ++ (List.range 10).map (· + 10) ++ [21],
   [20] ++ ((List.range 10).map (· + 21)).reverse ++ [19],
   [2, 0, 3, 4], [4, 5, 6, 7, 8, 9, 10, 30, 31, 32, 1, 2]]

theorem fourLocalPaddingCyclesSuffice :
    (fourPaddingCycles.all (fun vs =>
      4 ≤ vs.length && vs.length % 2 == 0 && vs.eraseDups.length == vs.length) &&
      !((fourPaddingCycles[0]?.getD []).any (· < 3)) &&
      !((fourPaddingCycles[1]?.getD []).any (· < 3)) &&
      !((fourPaddingCycles[2]?.getD []).contains 1) &&
      !((fourPaddingCycles[3]?.getD []).contains 0) &&
      (let padded := (fourPaddingCycles.map cycleEdges).flatten
       (padded ++ localOddEdges).all fun e => padded.count e % 2 == localOddEdges.count e % 2)) =
      true := by
  native_decide

end BergeFulkerson.Round53
