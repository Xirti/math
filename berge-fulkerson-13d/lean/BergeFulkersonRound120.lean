import Lean

namespace BergeFulkersonRound120

theorem scaledRemainderBound (s k r h q cut : Int)
    (value : cut = s-k*r+2*(h-k*q)) (capacity : 2*h+1 ≤ cut) :
    k*r+2*(k*q)+1 ≤ s := by omega

theorem budgetFromExposure (m n r h q types weight budget : Int)
    (cutWeight : weight = r+2*q) (typesUsed : 2*h+1 ≤ types)
    (ledger : budget = m-n-r+weight-types) : budget ≤ m-n-2*(h-q)-1 := by omega

theorem noSmallRatioAtBudgetSix (s r q : Int)
    (positive : 5 ≤ r ∧ 1 ≤ q) (surplus : s-r ≤ 7) (scaled : 2*r+4*q+1 ≤ s) :
    False := by omega

theorem remainingRatios (q h : Int)
    (positive : 1 ≤ q ∧ q ≤ 3) (ratioBounds : q < h ∧ h ≤ 2*q) :
    h=2*q ∨ (q=2 ∧ h=3) ∨ (q=3 ∧ h=5) ∨ (q=3 ∧ h=4) := by omega

theorem positivityLeavesNoDiagonal (left right diagonal : Int)
    (children : 1 ≤ left ∧ 1 ≤ right) (nonneg : 0 ≤ diagonal)
    (uncross : 2=left+right+diagonal) : diagonal=0 ∧ left=1 ∧ right=1 := by omega

theorem mixedThreeSync (x y u z : Int)
    (support : u=1 ∨ u=2) (value : u*x+(3-u)*y=3*z) : x%3=y%3 := by
  rcases support with h | h <;> simp [h] at value <;> omega

theorem protectedExchange (a b c d scale : Int) (positive : 0 < scale)
    (totals : a+c=scale ∧ b+d=scale) (pZero : a=0 ∨ b=0) (qZero : c=0 ∨ d=0) :
    (a=scale ∧ b=0 ∧ c=0 ∧ d=scale) ∨ (a=0 ∧ b=scale ∧ c=scale ∧ d=0) := by omega

theorem fiveExposureAmplifies (k : Int) :
    k*(2*k+1) - (k+1)*(2*k-1) = 1 := by
  simp only [Int.mul_add, Int.mul_sub, Int.add_mul, Int.one_mul, Int.mul_one]
  omega

def threeQuarterFeasible (b c j : Nat) : Bool :=
  let r := 3+c+2*j
  let a := 1+c+3*j
  decide (1 ≤ b ∧ b+c+j=9 ∧ 5 ≤ r ∧ (b≠1 ∨ c%2=0) ∧
    a*b+(a*c+1)/2+(a*j+3)/4 ≤ 3*(r+6) ∧ (r≠5 ∨ a*b≤2*(r+6)))

def threeQuarterRemaining : List (Nat × Nat × Nat) :=
  (List.range 10).flatMap fun b =>
    (List.range 10).flatMap fun c =>
      ((List.range 10).filter (threeQuarterFeasible b c)).map fun j => (b,c,j)

theorem threeQuarterCount : threeQuarterRemaining =
    [(1,0,8), (1,8,0), (2,7,0), (3,6,0), (4,5,0), (5,4,0), (6,3,0), (7,2,0)] := by
  decide

end BergeFulkersonRound120
