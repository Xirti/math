import Lean

namespace BergeFulkersonRound115

theorem fourFormsCover (a b : Int)
    (bounds : 0≤a ∧ a<3 ∧ 0≤b ∧ b<3) :
    a=0 ∨ b=0 ∨ (a+b)%3=0 ∨ (a-b)%3=0 := by
  have aOptions : a=0 ∨ a=1 ∨ a=2 := by omega
  rcases aOptions with h | h | h <;> rw [h] <;> omega

theorem pairCountContradiction (coincidences : Nat)
    (fourForms : coincidences = 4*3) (coveredPairs : 15 ≤ coincidences) :
    False := by omega

theorem sameTerminalBigLedger (a b : Int)
    (patterns : (a=2 ∧ b=2) ∨ (a=0 ∧ b=1) ∨ (a=1 ∧ b=0)) :
    (4-a-b)%3=0 ∧ 0≤4-a-b := by omega

theorem sameTerminalSmallLedger (a b first second : Int)
    (patterns : (a=2 ∧ b=2) ∨ (a=0 ∧ b=1) ∨ (a=1 ∧ b=0))
    (hitBounds : 0≤first ∧ first≤1 ∧ 0≤second ∧ second≤1)
    (sameAnchor : first+second=2 → a=2 ∧ b=2) :
    (2+a+b-3*first-3*second)%3=0 ∧ 0≤2+a+b-3*first-3*second := by omega

theorem branchLargeWeights (a b c : Int)
    (bounds : a≤2 ∧ b≤2 ∧ c≤2) (degree : a+b+c=6) :
    a=2 ∧ b=2 ∧ c=2 := by omega

theorem negativeEdgeForcesAnchor (row anchor shift : Int)
    (rowNonneg : 0≤row) (anchorCap : anchor≤1) (negative : shift = -1)
    (identity : row=anchor+shift) : anchor=1 := by omega

theorem cyclicRepairLedger (x large small carriers chosen rest : Int)
    (original : 3*x=2*large+small)
    (cyclicRelation : carriers=chosen+large-small)
    (partition : small=chosen+rest) :
    3*x=2*carriers+chosen+3*rest := by omega

theorem singleEmptyCarrierLedger (k p q inside outside : Int)
    (bound : 1≤k) (nonneg : 0≤p ∧ 0≤q ∧ 0≤outside ∧ inside≤1)
    (degree : 2*k+outside-inside=1-p-q) :
    k=1 ∧ inside=1 ∧ outside=0 ∧ p=0 ∧ q=0 := by omega

theorem outsideStarResidue (h k l : Int)
    (sizes : h=3 ∨ h=5)
    (residues : 0≤k ∧ k<3 ∧ 0≤l ∧ l<3)
    (degree : ((7-h)*k+(h-1)*l)%3=0) : k=l := by
  rcases sizes with hz | hz <;> rw [hz] at degree <;> omega

theorem insideStarResidue (h k l : Int)
    (sizes : h=1 ∨ h=3)
    (residues : 0≤k ∧ k<3 ∧ 0≤l ∧ l<3)
    (degree : ((5-h)*k+(h+1)*l)%3=0) : k=l := by
  rcases sizes with hz | hz <;> rw [hz] at degree <;> omega

theorem oppositeImbalance (k l : Int)
    (residues : 0≤k ∧ k<3 ∧ 0≤l ∧ l<3)
    (degree : (2*k-2*l)%3=0) : k=l := by omega

theorem lastEmptyCoefficient (a b c d e empty : Int)
    (others : 0≤a ∧ 0≤b ∧ 0≤c ∧ 0≤d ∧ 0≤e)
    (degree : a+b+c+d+e+empty=1) : empty≤1 := by omega

end BergeFulkersonRound115
