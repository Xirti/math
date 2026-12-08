import Lean

namespace BergeFulkerson.Round219

theorem smallShoreCounts (left right leftBudget rightBudget : Nat)
    (hleft : 1 ≤ left ∧ left ≤ 3) (hright : left ≤ right ∧ right ≤ 3)
    (hleftBudget : 2 * left + 2 ≤ leftBudget)
    (hrightBudget : 2 * right + 2 ≤ rightBudget)
    (htotal : leftBudget + rightBudget ≤ 12) :
    (left = 1 ∧ right = 1) ∨
      (left = 1 ∧ right = 2) ∨
      (left = 1 ∧ right = 3) ∨
      (left = 2 ∧ right = 2 ∧ leftBudget = 6 ∧ rightBudget = 6) := by
  omega

theorem branchNeighborsOutside (outside leafNeighbors branchEdges : Nat)
    (hedges : branchEdges ≤ 3) (hdegree : 2 * branchEdges + leafNeighbors = 12)
    (houtside : leafNeighbors + 4 ≤ outside) : 10 ≤ outside := by
  omega

theorem exactOutsideBudget (unionVertices unionExcess outside outsideExcess : Nat)
    (hbudget : unionVertices + unionExcess + outside + outsideExcess = 22)
    (hunion : 12 ≤ unionVertices + unionExcess)
    (houtside : 10 ≤ outside) : outside = 10 ∧ outsideExcess = 0 := by
  omega

theorem threeTypeMiddleRank
    (leftWidth leftRank rightWidth rightRank middleRank : Nat)
    (hleft : leftWidth = 3 ∧ leftRank ≥ 2)
    (hright : rightWidth + rightRank ≥ 4)
    (htotal : leftWidth + leftRank + rightWidth + rightRank + middleRank = 12) :
    middleRank + 2 ≤ 5 := by
  omega

def labelPairs : List (Nat × Nat) :=
  [(0,1), (0,2), (0,3), (1,2), (1,3), (2,3)]

def pairsCoveredByTwoStars (a b : Nat) : Nat :=
  (labelPairs.filter (fun (u, v) => a == u || a == v || b == u || b == v)).length

theorem twoStarsMissOnePair :
    (List.range 4).all (fun a =>
      (List.range 4).all (fun b => pairsCoveredByTwoStars a b ≤ 5)) = true := by
  decide

end BergeFulkerson.Round219
