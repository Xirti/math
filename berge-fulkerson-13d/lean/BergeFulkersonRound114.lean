import Lean

namespace BergeFulkersonRound114

theorem faceCannotFractional (k l p q other : Int)
    (kRange : k=1 ∨ k=2) (lNonneg : 0≤l)
    (portsNonneg : 0≤p ∧ 0≤q ∧ 0≤other)
    (ledger : 2*(k+l)=3*(1-p-q-other)) : False := by omega

theorem faceCannotPartlySelect (k p q other : Int)
    (kRange : k=1 ∨ k=2)
    (ledger : 2*k+3=3*(1-p-q-other)) : False := by omega

theorem twoUnbalancedComponents (k l : Int)
    (bounds : 0≤k ∧ k<3 ∧ 0≤l ∧ l<3)
    (degree : (-k+l)%3=0) : k=l := by omega

theorem threeUnbalancedComponents (k a b : Int)
    (bounds : 0≤k ∧ k<3 ∧ 0≤a ∧ a<3 ∧ 0≤b ∧ b<3)
    (degree : (-2*k+a+b)%3=0) (shadows : (a-b)%3=0) :
    k=a ∧ a=b := by omega

theorem compensate (x s t n p g : Int)
    (original : 3*x=2*s+t) (shift : 3*g=s-t) (row : p=n+g) :
    2*x=s+t-n+p := by omega

theorem allPairSumsCongruent (a b c : Int)
    (two : (b-c)%3=0) (total : (a+b+c)%3=0) :
    (a-b)%3=0 ∧ (a-c)%3=0 := by omega

theorem unitCannotBeOnTheta (m1 m2 n1 n2 big small : Int)
    (nonneg : 0≤m1 ∧ 0≤m2 ∧ 0≤n1 ∧ 0≤n2)
    (nCaps : n1≤2 ∧ n2≤2)
    (total : m1+m2≤big ∧ n1+n2≤small)
    (unit : 2*big+small=3) :
    -2≤(m1-n1)-(m2-n2) ∧ (m1-n1)-(m2-n2)≤2 := by omega

theorem thetaBranchCapacity (a b c outside : Int)
    (edgeBounds : 2≤a ∧ 2≤b ∧ 2≤c) (outsideNonneg : 0≤outside)
    (degree : a+b+c+outside=6) : a=2 ∧ b=2 ∧ c=2 ∧ outside=0 := by omega

end BergeFulkersonRound114
