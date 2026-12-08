import Lean

namespace BergeFulkersonRound171

theorem nonnegativeOfStrictClearance {scale before rounded error₁ error₂ : Int}
    (positiveScale : 0 < scale) (strictlyFeasible : 0 < before)
    (firstError : 2 * error₁ ≤ scale) (secondError : 2 * error₂ ≤ scale)
    (change : before = scale * rounded + error₁ + error₂) :
    0 ≤ rounded := by
  by_cases nonnegative : 0 ≤ rounded
  · exact nonnegative
  · have product := Int.mul_le_mul_of_nonneg_left (show rounded ≤ -1 by omega)
      (Int.le_of_lt positiveScale)
    have bound : scale * rounded ≤ -scale := by simpa using product
    omega

theorem parityCorrectionDoesNotIncreaseCap (extra : Nat) : extra % 2 ≤ extra :=
  Nat.mod_le _ _

def bitAssignments : List (Nat × Nat × Nat) :=
  [0, 1].flatMap fun a => [0, 1].flatMap fun b => [0, 1].map fun c => (a,b,c)

def mismatchCount (p q : Nat × Nat × Nat) : Nat :=
  (if p.1 == q.1 then 0 else 1) +
  (if p.2.1 == q.2.1 then 0 else 1) +
  (if p.2.2 == q.2.2 then 0 else 1)

theorem noBooleanPointSatisfiesEveryClause :
    (bitAssignments.any fun p => bitAssignments.all fun q => 1 ≤ mismatchCount p q) = false :=
  by native_decide

end BergeFulkersonRound171
