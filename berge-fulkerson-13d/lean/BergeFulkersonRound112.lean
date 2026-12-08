import Lean

namespace BergeFulkersonRound112

theorem baseBounds (s t i p : Int)
    (sBounds : 0 ≤ s ∧ s ≤ 6)
    (tBounds : i ≤ t ∧ t ≤ 5+i) (iBounds : 0 ≤ i ∧ i ≤ 1)
    (ledger : 3*p=3*i+s-t) :
    -1 ≤ p ∧ p ≤ 2 := by omega

theorem positiveSaturation (s i o b p : Int)
    (sNonneg : 0 ≤ s) (iBounds : 0 ≤ i ∧ i ≤ 1)
    (oBounds : 0 ≤ o ∧ o ≤ 1) (bUse : b=0 ∨ b=1)
    (ledger : 3*p=3*i+s-(1+i+o+2*b)) (low : p = -1) :
    b=1 := by omega

theorem negativeSaturation (s i o b p : Int)
    (sCap : s ≤ 6) (iBounds : 0 ≤ i ∧ i ≤ 1)
    (oBounds : 0 ≤ o) (bUse : b=0 ∨ b=1)
    (ledger : 3*p=3*i+s-(1+i+o+2*b)) (high : p=2) :
    b=0 := by omega

theorem cannotAgreeOnOverlap (u v base entry sign : Int)
    (large : 2 ≤ u) (other : 1 ≤ v)
    (baseBounds : -1 ≤ base ∧ base ≤ 2)
    (unitBounds : 0 ≤ entry ∧ entry ≤ 1) (signed : sign = 1 ∨ sign = -1)
    (ledger : entry=base+sign*(u+v)) : False := by
  rcases signed with h | h <;> rw [h] at ledger <;> omega

theorem correctedTarget (x s i o anchors p shift residual : Int)
    (original : 3*x=2*s+i+o+anchors)
    (row : p=i+s-x+shift)
    (repair : residual=anchors-shift) :
    2*x=s+o+p+residual := by omega

theorem oneTransfer (a b c d dirA dirB : Int)
    (first : dirA=a-b) :
    b+b+d+(c-(dirA+dirB))=a+b+c+d-2*dirA-dirB := by omega

theorem twoTransfers (a b c d dirA dirB : Int) :
    b+d+(a-(dirA+dirB))+(c-(dirA+dirB))=a+b+c+d-2*dirA-2*dirB := by omega

theorem partitionCycleShift (shift : Int)
    (bounds : -2 ≤ shift ∧ shift ≤ 2) :
    ∃ a b : Int, -1 ≤ a ∧ a ≤ 1 ∧ -1 ≤ b ∧ b ≤ 1 ∧ shift=a+b := by
  by_cases h : shift < -1
  · exact ⟨-1, -1, by omega⟩
  by_cases h' : 1 < shift
  · exact ⟨1, 1, by omega⟩
  exact ⟨shift, 0, by omega⟩

/-- In the four-slot example the spokes identify the four choice counts,
    and a ring edge then forces every count to be a third of the scale. -/
theorem fourSlotsRequireThree (a b c d m : Int)
    (spokeAB : a=b) (spokeBC : b=c) (spokeCD : c=d)
    (ring : a+b+c=m) : m % 3 = 0 := by omega

theorem doubleOwnershipInner (k ell : Int) (equation : (4*k+2*ell)%3=0) :
    (k+ell+k)%3=0 := by omega

theorem doubleOwnershipBudget (k p q hits outside : Int)
    (nonneg : 0≤p ∧ 0≤q ∧ 0≤outside)
    (kRange : k=1 ∨ k=2) (hitBound : hits≤2)
    (ledger : 2*k=1-p-q+hits-outside) :
    k=1 ∧ 1≤hits ∧ 1+p-hits≤1 ∧ 1+q-hits≤1 := by omega

theorem noTwoSaturatedEdges (p q first second : Int)
    (threshold : q < 2*p) (firstSaturated : p ≤ first)
    (secondSaturated : p ≤ second) (budget : first+second ≤ q) :
    False := by omega

end BergeFulkersonRound112
