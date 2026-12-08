import Lean

namespace BergeFulkersonRound176

theorem jointCutBudget (a h b t u : Nat)
    (positive : 1 ≤ a) (forced : t + 1 ≤ 2*h)
    (alternatingPacking : u ≤ (a-1)*t + h+b)
    (enoughSlack : b+1 ≤ a+h) :
    u ≤ 2*a*h := by
  have scaled := Nat.mul_le_mul_left (a-1) forced
  have expandLeft : (a-1)*(t+1) = (a-1)*t+(a-1) := by
    rw [Nat.mul_add, Nat.mul_one]
  have expandRight : (a-1)*(2*h)+2*h = 2*a*h := by
    calc
      (a-1)*(2*h)+2*h = ((a-1)+1)*(2*h) := by
        rw [Nat.add_mul, Nat.one_mul]
      _ = a*(2*h) := by rw [Nat.sub_add_cancel positive]
      _ = 2*a*h := by rw [← Nat.mul_assoc a 2 h, Nat.mul_comm a 2]
  omega

theorem packedCrossings (r a h t additions removals u : Nat)
    (degreePositive : 1 ≤ r) (positive : 1 ≤ a)
    (nonmatchingCapacity : additions + (2*t+1) ≤ r+2*h)
    (changes : 2*u + removals = 2*(a*t)+additions) :
    u ≤ (a-1)*t+h+(r-1)/2 := by
  have expand : (a-1)*t+t = a*t := by
    calc
      (a-1)*t+t = ((a-1)+1)*t := by rw [Nat.add_mul, Nat.one_mul]
      _ = a*t := by rw [Nat.sub_add_cancel positive]
  omega

theorem binaryShoreBranch (parent outside left right : Nat)
    (parentBound : parent ≤ 13) (rootUsesOutside : 1 ≤ outside)
    (firstNontrivial : 9 ≤ left) (secondNontrivial : 9 ≤ right)
    (kotzigBudget : left+right+2*outside = parent+7) :
    parent=13 ∧ outside=1 ∧ left=9 ∧ right=9 := by omega

theorem girthSafeAveraging (n common totalCycles : Nat)
    (aboveAverage : 5*common ≥ 2*n)
    (cycleLengthBound : 3*totalCycles ≤ n) :
    15*(common-totalCycles) ≥ n := by omega

end BergeFulkersonRound176
