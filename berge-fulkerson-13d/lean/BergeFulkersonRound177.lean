import Lean

namespace BergeFulkersonRound177

theorem kotzigShoreCrossings (h branches epsilon p pp qq nonmatchingPP q : Nat)
    (branchBudget : branches+1 ≤ h)
    (offMatchingBudget : p+nonmatchingPP ≤ h+epsilon)
    (insideMatchingBudget : pp ≤ nonmatchingPP+branches)
    (pairedEndpoints : q+2*qq = 1+2*(p+pp)) :
    q+1 ≤ 4*h+2*epsilon := by omega

theorem onePossibleActiveWidth (b h t : Nat)
    (minWidth : b ≤ h+1) (oddParityBound : t ≤ h+b) (blocksUnit : 2*h < t) :
    h+1=b := by omega

theorem degreeSevenActiveWidths (w q : Nat)
    (nontrivial : 9 ≤ w) (widthOdd : w % 2=1) (crossingsOdd : q % 2=1)
    (cutCapacity : q ≤ w) (blocksUnit : 2*(w-7)+1 < q) :
    (w=9 ∧ (q=7 ∨ q=9)) ∨ (w=11 ∧ q=11) := by omega

theorem degreeEightActiveWidths (w q : Nat)
    (nontrivial : 10 ≤ w) (widthEven : w % 2=0) (crossingsOdd : q % 2=1)
    (cutCapacity : q ≤ w) (blocksUnit : 2*(w-8)+1 < q) :
    (w=10 ∧ (q=7 ∨ q=9)) ∨ (w=12 ∧ q=11) := by omega

theorem sevenNoCrossing (tau qC : Nat)
    (outsideBound : tau ≤ 3) (crossingsLower : 11 ≤ qC+2+tau)
    (crossingsOdd : qC % 2=1) (activeRatio : 4*(qC-1) ≤ 2*10) :
    False := by omega

theorem eightCrossingException (wT qT tau qC wB ad : Nat)
    (activeT : (wT=10 ∧ (qT=7 ∨ qT=9)) ∨ (wT=12 ∧ qT=11))
    (insideCutEven : wB % 2=0) (noDescent : wT < wB)
    (ratio : 4*(qC-1) ≤ 2*10) (crossingsOdd : qC % 2=1)
    (crossingsLower : 11 ≤ qC+2+tau) (exterior : tau+qT ≤ wT+1)
    (uncrossed : wB+10+2*ad=12+wT) :
    wT=10 ∧ qT=7 ∧ tau=4 ∧ qC=5 ∧ wB=12 ∧ ad=0 := by omega

theorem outsideSingletonDegree (a k t q : Nat)
    (degree : a+k+t=8) (outsideAttachment : a+k ≤ 4)
    (highCrossing : 7 ≤ q) (fewOmitted : k+t+q ≤ 11) :
    q=7 ∧ a=4 ∧ k=0 ∧ t=4 := by omega

theorem twoFlipsOnWidthTen (qN qK : Nat)
    (firstOdd : qN % 2=1) (secondOdd : qK % 2=1)
    (badCut : (5 < qN ∨ 5 < qK) → qN+qK ≤ 11) :
    qN+qK ≤ 10 := by
  by_cases high : 5 < qN ∨ 5 < qK
  · have bound := badCut high
    omega
  · omega

theorem twoFlipsOnWiderCut (w qN qK : Nat)
    (width : 12 ≤ w) (widthEven : w % 2=0)
    (firstOdd : qN % 2=1) (secondOdd : qK % 2=1)
    (bound : qN+qK+17 ≤ 3*w) :
    qN+qK ≤ 4*(w-8)+2 := by omega

theorem degreeSixPureProfile (a k : Nat)
    (card : a+k=12) (degree : 2*a+k=18) : a=6 ∧ k=6 := by omega

theorem degreeSixMixedProfile (a k c j : Nat)
    (card : a+k+c=12) (irregular : 4 ≤ c)
    (heavy : 1+2*j ≤ a) (light : 6 ≤ k+j) (oneHeavy : 1 ≤ j) :
    a=3 ∧ k=5 ∧ c=4 ∧ j=1 ∧ 18-(2*a+k)=7 := by omega

end BergeFulkersonRound177
