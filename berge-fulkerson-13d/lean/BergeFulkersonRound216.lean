import Lean

namespace BergeFulkerson.Round216

theorem twoExceptionalTerminalsAtNine
    (leftDimension rightDimension leftCost rightCost ambient : Nat)
    (hl : 6 ≤ leftDimension) (hr : 6 ≤ rightDimension)
    (hlc : 3 ≤ leftCost) (hrc : 3 ≤ rightCost)
    (hrootLeft : leftDimension + rightCost ≤ ambient)
    (hrootRight : rightDimension + leftCost ≤ ambient) (hambient : ambient ≤ 9) :
    leftDimension = 6 ∧ rightDimension = 6 ∧ leftCost = 3 ∧ rightCost = 3 ∧ ambient = 9 := by
  omega

theorem pathBudget (a b c d : Nat)
    (ha : 3 ≤ a) (hb : 3 ≤ b) (hc : 3 ≤ c) (hd : 3 ≤ d)
    (htotal : a + b + c + d ≤ 12) : a = 3 ∧ b = 3 ∧ c = 3 ∧ d = 3 := by
  omega

theorem tightLocalCutUsesBothNeighbors (d n : Nat)
    (hcut : d + 4 = 4 + n) (hodd : 4 ≤ d + n) (hcount : n ≤ 2) :
    d = 2 ∧ n = 2 := by
  omega

theorem reducedDimensionAtMostNine (oldVertices oldTypes vertices types : Nat)
    (hold : oldTypes = oldVertices + 9)
    (hvertices : vertices + 2 = oldVertices) (htypes : types + 4 = oldTypes) :
    types + 2 ≤ vertices + 9 := by
  omega

theorem reservedSlotsLeaveRoom
    (scale parallelUses parallelInReserved remainingConflicts : Nat)
    (huses : parallelUses = 3 * scale)
    (hreserved : parallelInReserved ≤ scale) (hconflicts : remainingConflicts ≤ scale) :
    scale + parallelInReserved + remainingConflicts ≤ parallelUses := by
  omega

def oldEdges : List (Nat × Nat × Nat) :=
  [(0, 1, 2), (2, 3, 2), (4, 6, 2), (5, 8, 3), (7, 9, 3),
   (0, 2, 1), (1, 5, 1), (3, 7, 1), (4, 8, 1), (6, 9, 1),
   (0, 4, 1), (1, 3, 1), (2, 6, 1)]

def reducedEdges : List (Nat × Nat × Nat) :=
  oldEdges.filter (fun (u, v, _) => u ≥ 2 && v ≥ 2) ++ [(2, 3, 1), (4, 5, 1)]

def cutCapacity (edges : List (Nat × Nat × Nat)) (shore : List Nat) : Nat :=
  edges.foldl (fun total (u, v, weight) =>
    if shore.contains u != shore.contains v then total + weight else total) 0

theorem counterexampleCut :
    cutCapacity oldEdges [2, 3, 6, 7, 9] = 4 ∧
      cutCapacity reducedEdges [2, 3, 6, 7, 9] = 2 := by
  decide

end BergeFulkerson.Round216
