import Lean

namespace BergeFulkersonRound109

/-- An odd scale cannot conceal either the parity or the sign of the budget. -/
theorem oddScaledBudget (scale budget count bound : Int)
    (scalePos : 0 < scale) (scaleOdd : scale % 2 = 1)
    (countNonneg : 0 ≤ count) (scaled : scale * budget = 2 * count)
    (within : budget ≤ bound) :
    0 ≤ budget ∧ budget % 2 = 0 ∧ (0 < budget → 2 ≤ bound) := by
  have prodNonneg : 0 ≤ scale * budget := by omega
  have budgetNonneg : 0 ≤ budget := by
    by_cases h : 0 ≤ budget
    · exact h
    · have hneg : budget < 0 := by omega
      have hprod := Int.mul_neg_of_pos_of_neg scalePos hneg
      omega
  have parity := Int.mul_emod scale budget 2
  rw [scaleOdd, scaled] at parity
  have budgetEven : budget % 2 = 0 := by omega
  omega

theorem signedSelectorSaturation
    (load penalty reward extra : Int)
    (positive : 0 < load) (even : load % 2 = 0)
    (penaltyBounds : 0 ≤ penalty ∧ penalty ≤ 1)
    (otherNonneg : 0 ≤ reward ∧ 0 ≤ extra)
    (ledger : load + extra = 1 + penalty - reward) :
    load = 2 ∧ penalty = 1 ∧ reward = 0 ∧ extra = 0 := by omega

theorem pathSizes (p q : Int) (total : p + q = 8)
    (pOdd : p % 2 = 1) (qOdd : q % 2 = 1) (pPos : 0 < p) (ordered : p ≤ q) :
    (p = 1 ∧ q = 7) ∨ (p = 3 ∧ q = 5) := by omega

/-- Both coordinates are scaled by three. -/
theorem weightTwoFour (a b : Int)
    (bounds : 0 ≤ a ∧ a ≤ 3 ∧ 0 ≤ b ∧ b ≤ 3)
    (fractional : a = 1 ∨ a = 2 ∨ b = 1 ∨ b = 2)
    (ledger : 2*a+4*b=6) : a=1 ∧ b=1 := by omega

theorem triangleInsideBalance (hits c : Int) (coordBounds : 0 ≤ c ∧ c ≤ 3)
    (ledger : 3*hits-2=3+c) : hits=2 ∧ c=1 := by omega

theorem triangleTwoSix (a b budget : Int)
    (bounds : 0 ≤ a ∧ a ≤ 3 ∧ 0 ≤ b ∧ b ≤ 3)
    (fractional : a=1 ∨ a=2 ∨ b=1 ∨ b=2)
    (cap : budget≤4) (even : budget%2=0) (ledger : 4*a+8*b=3*budget) :
    a=1 ∧ b=1 ∧ budget=4 := by omega

theorem triangleFourFour (a b budget : Int)
    (aFrac : a=1 ∨ a=2) (bFrac : b=1 ∨ b=2)
    (cap : budget≤4) (ledger : 6*a+6*b=3*budget) :
    a=1 ∧ b=1 ∧ budget=4 := by omega

theorem triangleRestricted (a b hits shadow : Int)
    (aFrac : a=1 ∨ a=2) (bInt : b=0 ∨ b=3)
    (hitsBounds : 0≤hits ∧ hits≤1) (shadowBounds : 0≤shadow ∧ shadow≤3)
    (shadowOdd : shadow%2=1)
    (ledger : 6*a+6*b=3*(1-shadow+2*hits)) :
    a=1 ∧ b=0 ∧ hits=1 ∧ shadow=1 := by omega

theorem outsideShadows (e f : Int) :
    3*e+3*f-2 ≠ 0 := by omega

theorem branchParity (base sign : Int)
    (emptyBound : 0 ≤ base ∧ base ≤ 1)
    (singletonBound : 0 ≤ base-sign ∧ base-sign ≤ 1) :
    (sign = 1 → base = 1) ∧ (sign = -1 → base = 0) := by omega

theorem oddBranchSingleChild (children count : Int)
    (baseZero : count = 0) (treeLedger : count = 1 - children) :
    children = 1 := by omega

end BergeFulkersonRound109
