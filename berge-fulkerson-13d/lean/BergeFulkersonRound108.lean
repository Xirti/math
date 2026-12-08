import Lean

namespace BergeFulkersonRound108

/-- All coordinates are scaled by three. A group which is partly used forces
    the first selected and first unselected large coordinates to be 1 and 0. -/
theorem partialGroup (selected unselected beta : Int)
    (bounds : 0≤selected ∧ selected≤3 ∧ 0≤unselected ∧ unselected≤3)
    (hit : selected+beta=3) (miss : unselected+beta=0) :
    selected=3 ∧ unselected=0 ∧ beta=0 := by omega

theorem anchorParity (sum half : Int) (even : sum=2*half) (total : sum=3) : False := by omega

theorem forcedIntegralGroup (size : Int) (k : Int) (used : Int)
    (sizeBound : 2≤size) (frac : k=1 ∨ k=2) (use : used=0 ∨ used=1) :
    0 < (size-1)*k+3*used ∧ 3*used < (size-1)*k+3*used := by
  rcases frac with h | h <;> rw [h] <;> omega

theorem oneEmptySizes (p q s : Int) (sum : p+q+s=10)
    (pRange : 2≤p ∧ p≤4 ∧ p%2=0)
    (qRange : 1≤q ∧ q≤3 ∧ q%2=1) (sRange : 1≤s ∧ s≤3 ∧ s%2=1) :
    p=4 ∧ q=3 ∧ s=3 := by omega

theorem fractionalSingleton (n k : Int) (minSize : 2≤n) (h : k=1 ∨ k=2) :
    2≤n*k := by rcases h with e | e <;> rw [e] <;> omega

/-- In the double-empty case the contribution of constant groups is an even
    integer at most two, independent of which active groups are partially used. -/
theorem doubleEmptyBudget (shadow full partialCount budget : Int)
    (shadowBound : 0≤shadow ∧ shadow≤2) (fullBound : 0≤full ∧ full≤2)
    (partialBound : 0≤partialCount) (cutOdd : (shadow+full+partialCount)%2=1)
    (ledger : budget=1-shadow+full-partialCount) : budget≤2 ∧ budget%2=0 := by omega

theorem fiveByFiveFractional (a b budget : Int) (bounds : 0≤a ∧ 0≤b)
    (oneFractional : a=1 ∨ a=2 ∨ b=1 ∨ b=2)
    (ledger : 6*a+6*b=3*budget) (cap : budget≤2) :
    (a=1 ∧ b=0 ∨ a=0 ∧ b=1) ∧ budget=2 := by omega

theorem doubledFractionCounts (n3 n4 eps3 eps4 : Int)
    (n3Cong : n3%3=1) (n4Cong : n4%3=1)
    (count3 : 0≤n3 ∧ n3≤4) (count4 : 0≤n4 ∧ n4≤4)
    (ep3 : 3*eps3≤2+n3) (ep4 : 3*eps4≤2+n4)
    (fill : n3+n4≤eps3+eps4) : n3=1 ∧ n4=1 ∧ eps3+eps4=2 := by omega

theorem differenceTwoThirds (delta k : Int) (binaryDifference : -1≤delta ∧ delta≤1)
    (representation : 3*delta=2*k) : delta=0 := by omega

theorem threeCrossRepair (s e1 e2 e3 e4 : Int)
    (bounds : 0≤s ∧ s≤1 ∧ 0≤e1 ∧ e1≤1 ∧ 0≤e2 ∧ e2≤1 ∧
      0≤e3 ∧ e3≤1 ∧ 0≤e4 ∧ e4≤1) :
    0≤1-s ∧ 0≤1-e1 ∧ 0≤2-e2 ∧ 0≤2-e3 ∧ 0≤1-e4 := by omega

/-- An odd arc with an even number of intermediate labels in each group
    leaves a first post-anchor label at even distance. -/
theorem circularParityClash (oddArc nextGap countA countB traversed : Int)
    (odd : oddArc%2=1) (a : countA%2=0) (b : countB%2=0)
    (many : traversed=countA+countB+1)
    (sameParity : (oddArc+nextGap)%2=traversed%2) : nextGap%2=0 := by omega

end BergeFulkersonRound108
