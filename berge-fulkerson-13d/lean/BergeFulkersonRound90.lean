import Lean

namespace BergeFulkersonRound90

theorem largeReferenceCut (s cut removed added : Nat)
    (capacity : added ≤ cut) (large : 2 * s ≤ cut + 1)
    (sameParity : removed % 2 = added % 2) :
    2 * s + added ≤ 2 * cut + removed := by
  omega

theorem cubicReferenceCuts (cut removed added : Nat)
    (capacity : added ≤ cut) (cutParity : cut % 2 = 1)
    (sameParity : removed % 2 = added % 2) :
    (6 + added ≤ 2 * cut + removed) ↔
      ((cut = 1 → 4 + added ≤ removed) ∧ (cut = 3 → added ≤ removed)) := by
  omega

theorem twoSplitShores (s cut : Nat)
    (oddDegree : s % 2 = 1) (oddCut : cut % 2 = 1)
    (connectivity : 2 * s ≤ cut + 2) : 2 * s ≤ cut + 1 := by
  omega

theorem oneSplitShore (s cut removed added : Nat)
    (oddDegree : s % 2 = 1) (oddCut : cut % 2 = 1)
    (connectivity : s ≤ cut + 1)
    (charging : added ≤ removed + 1)
    (sameParity : removed % 2 = added % 2) :
    2 * s + added ≤ 2 * cut + removed := by
  omega

theorem rootedTutteBudget (s oddComponents barrier : Nat)
    (positive : 0 < s)
    (capacity : s * oddComponents ≤ s * barrier + (s - 1)) :
    oddComponents ≤ barrier := by
  by_cases enough : oddComponents ≤ barrier
  · exact enough
  · have order : barrier + 1 ≤ oddComponents := by omega
    have lower : s * (barrier + 1) ≤ s * oddComponents := Nat.mul_le_mul_left s order
    rw [Nat.mul_add, Nat.mul_one] at lower
    omega

theorem bridgeTightnessGap (maximum first second : Nat)
    (firstGap : first = maximum ∨ first + 6 ≤ maximum)
    (secondGap : second = maximum ∨ second + 6 ≤ maximum) :
    first + second + 4 ≠ 2 * maximum := by
  omega

end BergeFulkersonRound90
