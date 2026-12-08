import Lean

namespace BergeFulkersonRound174

theorem unsafeCutInDegreeFive (w q : Nat)
    (wide : 7 ≤ w) (oddWidth : w % 2 = 1) (oddCross : q % 2 = 1) (cross : q ≤ w)
    (insufficient : 2*w-q < 9) : w = 7 ∧ q = 7 := by omega

theorem shortFlipPreservesInsertion (w r q qNew : Nat)
    (width : r+2 ≤ w) (oddOld : q % 2=1) (oddNew : qNew % 2=1)
    (strictBudget : q-1 < 2*(w-r)) (rise : qNew ≤ q+3) :
    2*r-1 ≤ 2*w-qNew := by omega

theorem twoThreeCrossingCutsNotEnough (scale mass₁ mass₂ : Int)
    (remaining : 0 < scale) (first : 3*mass₁ ≤ scale) (second : 3*mass₂ ≤ scale) :
    mass₁+mass₂ < scale := by omega

theorem tightTutteBudget (r q s h d c a b : Nat)
    (degree : 4 ≤ r) (excess : s ≤ q) (retained : 1 ≤ d)
    (deleted : a+b ≤ 2)
    (cutBudget : r*q+2*h+2*d+c ≤ r*s+2*a+b) :
    q=s ∧ h≤1 ∧
    (h=0 → b+c≤2) ∧
    (h=1 → d=1 ∧ c=0 ∧ a=2 ∧ b=0) := by
  have prod : 4*(q-s) ≤ r*(q-s) := Nat.mul_le_mul_right (q-s) degree
  have identity : r*q = r*s + r*(q-s) := by
    rw [← Nat.mul_add, Nat.add_sub_of_le excess]
  omega

theorem retainedMatchingCrossCount (s t crossingFromBarrier : Nat)
    (twoDeletedEdges : t ≤ 2) (singletons : 4-t ≤ s-1)
    (crossing : crossingFromBarrier + (s-1-(4-t)) = s-2) :
    crossingFromBarrier+t=3 := by omega

end BergeFulkersonRound174
