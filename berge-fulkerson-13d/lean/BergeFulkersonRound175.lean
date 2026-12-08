import Lean

namespace BergeFulkersonRound175

theorem exclusionCountBoundsBarriers (r k q s h d c a b : Nat)
    (enoughDegree : k ≤ r) (excess : s ≤ q) (evenGap : q % 2 = s % 2)
    (retained : 1 ≤ d) (deleted : a+b ≤ k)
    (exactBudget : r*q+2*h+2*d+c = r*s+2*a+b) :
    q=s ∧ h+1≤k := by
  have expand : r*q = r*s + r*(q-s) := by
    rw [← Nat.mul_add, Nat.add_sub_of_le excess]
  have equal : q=s := by
    by_cases eq : q=s
    · exact eq
    · have twice : 2 ≤ q-s := by omega
      have large := Nat.mul_le_mul_left r twice
      omega
  omega

theorem threeDeletionSaturation (h d c a b : Nat)
    (retained : 1 ≤ d) (deleted : a+b ≤ 3)
    (exactBudget : 2*h+2*d+c=2*a+b) :
    h≤2 ∧ (h=2 → d=1 ∧ c=0 ∧ a=3 ∧ b=0) ∧ (h=0 → b+c≤4) := by
  omega

theorem twoOddComponentsCrossThree (a b : Nat)
    (first : a≤1) (second : b≤1) (together : a+b=2) : a=1 ∧ b=1 := by omega

theorem uncrossedCutIsFullOrSingle (qB qC mB mT : Nat)
    (newCut : qB+qC=8) (newCap : qB≤7) (outside : qC≤3) (outsideOdd : qC % 2=1)
    (oldCut : mB+qC=1+mT) (oldCap : mT≤3) (oddB : mB % 2=1) :
    qB=7 ∨ mB=1 := by omega

theorem lengthenedPentagonHasOddTotal (k : Nat) :
    (1+k+1+k+1) % 2 = 1 := by omega

end BergeFulkersonRound175
