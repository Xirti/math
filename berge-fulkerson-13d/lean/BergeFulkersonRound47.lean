import Lean

namespace BergeFulkerson.Round47

private def basisValue {α : Type} [DecidableEq α] (label row : α) : Int :=
  if label = row then 1 else 0

theorem basisRectangleDirection {α : Type} [DecidableEq α] (a b c d : α)
    (firstSideChanges : a ≠ b)
    (rectangle : ∀ row,
      basisValue a row + basisValue d row = basisValue b row + basisValue c row) :
    a = c ∧ b = d := by
  have ca : c = a := by
    have atA := rectangle a
    by_cases hc : c = a
    · exact hc
    · by_cases hd : d = a <;> simp [basisValue, Ne.symm firstSideChanges, hc, hd] at atA
  have db : d = b := by
    have atB := rectangle b
    by_cases hd : d = b
    · exact hd
    · simp [basisValue, firstSideChanges, ca, hd] at atB
  exact ⟨ca.symm, db.symm⟩

theorem labelCannotFitOneCategory (capacity : Nat) (positive : 1 ≤ capacity) :
    ¬ 2 * capacity ≤ 1 := by omega

theorem oneContributorInHalfUnits (counts : List Nat) (total : counts.sum = 1) :
    counts.count 1 = 1 := by
  induction counts with
  | nil => simp at total
  | cons count tail ih =>
    simp only [List.sum_cons] at total
    by_cases zero : count = 0
    · simp [zero, ih (by omega)]
    · have one : count = 1 := by omega
      have tailSum : tail.sum = 0 := by omega
      have tailCount : tail.count 1 = 0 := by
        clear total ih
        induction tail with
        | nil => rfl
        | cons entry rest ih =>
          simp only [List.sum_cons] at tailSum
          have entryZero : entry = 0 := by omega
          simp [entryZero, ih (by omega)]
      simp [one, tailCount]

theorem equalOneFromThreePairSums (a ab ac bc : Int)
    (pairIdentity : 2 * a = ab + ac - bc) : (ab + ac - bc) % 2 = 0 := by
  omega

theorem degreeFourExcludesTwoOrFour (categories : Nat)
    (choice : categories = 2 ∨ categories = 4)
    (weight : 3 + (6 - categories) ≤ 4) : False := by
  omega

theorem degreeFiveContributorGivesFour (categories : Nat)
    (choice : categories = 2 ∨ categories = 4)
    (weight : 3 + (6 - categories) ≤ 5) : categories = 4 := by
  omega

theorem degreeFiveNotPartitionedIntoFours (contributors : Nat) :
    4 * contributors ≠ 10 := by omega

theorem evenExampleHeavyPair (d : Nat) (large : 6 ≤ d) :
    3 + (2 * d - 7) = 2 * (d - 2) := by omega

end BergeFulkerson.Round47
