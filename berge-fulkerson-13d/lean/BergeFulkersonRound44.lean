import Lean

namespace BergeFulkerson.Round44

theorem heightBudgetDominates (slack height : Nat) (active : slack < height) :
    slack * height ≤ (height - 1) * (slack + 1) := by
  have heightSplit : height - 1 + 1 = height := by omega
  calc
    slack * height = slack * (height - 1 + 1) := by rw [heightSplit]
    _ = slack * (height - 1) + slack := by rw [Nat.mul_add, Nat.mul_one]
    _ ≤ slack * (height - 1) + (height - 1) := by omega
    _ = (height - 1) * (slack + 1) := by rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm slack]

theorem activeUnitPaysGap (r s probability unitWeight : Nat)
    (expectation : (s + 1) * probability + unitWeight ≤ s * r) :
    (s + 1) * probability ≤ s * r - unitWeight := by
  omega

theorem sevenHeightTwoConstraints (defects units : Nat)
    (bound : 4 * 3 + 2 * (defects - 1) + units ≤ 2 * 7) :
    defects ≤ 2 ∧ (defects = 2 → units = 0) ∧ units ≤ 2 := by
  omega

theorem twoZeroRowsClearBudget (remainingBudgetTwice : Nat)
    (afterDiscount : remainingBudgetTwice + 2 ≤ 7) :
    remainingBudgetTwice < 2 * 3 := by
  omega

theorem sixSlotsLeaveTwoUnits (saturated missing units : Nat)
    (onePerSlot : saturated = 6)
    (allRows : saturated + missing = 7)
    (totalHeight : 2 * saturated + units = 2 * 7) :
    missing = 1 ∧ units = 2 := by
  omega

theorem exceptionalRayHeightEven (height valueAtAllOnes : Nat)
    (pairCoverage : 2 * valueAtAllOnes = height) : height % 2 = 0 := by
  omega

private abbrev Edge := Nat × Nat

private def slots : List (List Edge) :=
  [[(0, 5), (1, 6), (2, 7), (3, 8), (4, 9)],
   [(0, 5), (1, 2), (3, 4), (7, 9), (6, 8)],
   [(1, 6), (2, 3), (0, 4), (5, 8), (7, 9)],
   [(2, 7), (3, 4), (0, 1), (6, 9), (5, 8)],
   [(3, 8), (0, 4), (1, 2), (5, 7), (6, 9)],
   [(4, 9), (0, 1), (2, 3), (6, 8), (5, 7)]]

private def shores : List (List Nat) :=
  [[0, 1, 2, 3, 4], [0, 1, 6, 9, 4], [1, 2, 7, 5, 0],
   [2, 3, 8, 6, 1], [3, 4, 9, 7, 2], [4, 0, 5, 8, 3]]

private def petersenEdges : List Edge :=
  [(0, 1), (1, 2), (2, 3), (3, 4), (0, 4),
   (5, 7), (6, 8), (7, 9), (5, 8), (6, 9),
   (0, 5), (1, 6), (2, 7), (3, 8), (4, 9)]

private def incidence (slot : List Edge) (vertex : Nat) : Nat :=
  (slot.filter fun (a, b) => a == vertex || b == vertex).length

private def crossing (shore : List Nat) (slot : List Edge) : Nat :=
  (slot.filter fun (a, b) => shore.contains a != shore.contains b).length

theorem petersenSixSlotsAndFacetTable :
    (slots.all fun slot => (List.range 10).all fun v => incidence slot v == 1) = true ∧
    (slots.flatten.all fun edge => petersenEdges.contains edge) = true ∧
    (petersenEdges.all fun edge => slots.flatten.count edge == 2) = true ∧
    (shores.map fun shore => slots.map (crossing shore)) =
      [[5, 1, 1, 1, 1, 1], [1, 5, 1, 1, 1, 1], [1, 1, 5, 1, 1, 1],
       [1, 1, 1, 5, 1, 1], [1, 1, 1, 1, 5, 1], [1, 1, 1, 1, 1, 5]] := by
  decide

end BergeFulkerson.Round44
