import Lean

namespace BergeFulkersonRound106

/-- A mixed contraction moves two vertices into the opposite shore. `q` counts
    their old edges to that shore, excluding the third contracted vertex. -/
theorem mixedContractionBudget (r a b q toOld cut newCut oldK newK : Int)
    (degrees : 2*r = 2*a+b+q+toOld) (triangle : a+b=r)
    (cutChange : newCut = cut+toOld-b-q) (gain : newK ≤ oldK+q) (qNonneg : 0 ≤ q) :
    newCut = cut-2*q ∧ newCut-r+newK ≤ cut-r+oldK := by omega

theorem componentBound (slack oldK totalOddSlack totalEvenCap extra ownSlack ownK K : Int)
    (budget : slack+oldK ≤ K) (ledger : slack = totalOddSlack+totalEvenCap+extra)
    (parts : 0 ≤ totalOddSlack ∧ 0 ≤ totalEvenCap ∧ 0 ≤ extra)
    (subset : ownSlack ≤ totalOddSlack ∧ ownK ≤ oldK) :
    ownSlack+ownK ≤ K ∧ totalEvenCap+ownK ≤ K := by omega

theorem sparseSupport (vertices edges degree budget : Int)
    (minDegree : 3*vertices ≤ 2*edges) (excess : edges-vertices ≤ degree+budget) :
    vertices ≤ 2*(degree+budget) ∧ edges ≤ 3*(degree+budget) := by omega

/-- Positivity on the support cut turns the count of cut edges in the exposed
    matching into a bound on the slack numerator q. -/
theorem exposedDeficit (d h q y : Int)
    (total : y = d+2*(h-q)) (forced : 2*h+1 ≤ y) : 2*q+1 ≤ d := by omega

theorem sharpWitness (r s d q h : Int)
    (dDef : d=s-r) (rLarge : 4 ≤ r) (dCap : d ≤ 5)
    (qPos : 1 ≤ q) (qSmall : 2*q+1 ≤ d) (lessOne : q < h)
    (average : r*h ≤ s*q) :
    (q=1 ∧ h=2) ∨ (q=2 ∧ h=4) ∨ (q=2 ∧ h=3 ∧ d=5) := by
  have hBound : h ≤ 4 := by
    by_cases ht : h ≤ 4
    · exact ht
    have big : 5 ≤ h := by omega
    have l : r*5 ≤ r*h := Int.mul_le_mul_of_nonneg_left big (by omega)
    have rgt : s*q ≤ s*2 := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    omega
  have qs : q=1 ∨ q=2 := by omega
  have hs : h=2 ∨ h=3 ∨ h=4 := by omega
  rcases qs with e | e <;> subst q <;>
    rcases hs with f | f | f <;> subst h <;> omega

/-- At r=6,7,8 the union bound for seven-label exposed cuts exceeds the
    total number of edge types. Its r=9 boundary forces 39 edge types. -/
theorem witnessCounts (r a m weak heavy : Int)
    (range : 6 ≤ r ∧ r ≤ 9) (largeRows : a=2*r-5)
    (edgeBound : m≤3*(r+4)) (union : weak+heavy≤m)
    (weakCount : a*(10-r) ≤ weak) (heavyCount : a*(r-3) ≤ 3*heavy) :
    r=9 ∧ m=39 ∧ weak+heavy=m := by
  have rs : r=6 ∨ r=7 ∨ r=8 ∨ r=9 := by omega
  rcases rs with e | e | e | e <;> subst r <;> omega

theorem unitCounts (r a m n units : Int)
    (range : 4 ≤ r ∧ r ≤ 5) (bigRows : a=2*r-5)
    (bound : m-n ≤ r+4) (localSum : units≤2*(m-n))
    (force : a*(10-r)≤units) : False := by
  have rs : r=4 ∨ r=5 := by omega
  rcases rs with e | e <;> subst r <;> omega

theorem cubicBudget (n m tree r cutTypes cutWeight k : Int)
    (kernel : k=m-cutTypes-n+tree) (cubic : 2*m=3*n)
    (degree : r=3) (unit : cutWeight=cutTypes) (trees : 0 ≤ tree) :
    2*((cutWeight-r)+k) = n-6+2*tree ∧ n-6 ≤ 2*((cutWeight-r)+k) := by omega

/-- The degree-eleven pure coefficients need more distinct labels than the
    cut can supply under budget five. -/
theorem elevenLabels (cut a slack : Int) (defn : cut=11+slack)
    (smallEven : slack≤5 ∧ slack%2=0) (big : a=16) (unit : a≤cut) : False := by omega

theorem tenLabels (cut slack a rank : Int) (defn : cut=10+slack)
    (budget : slack+rank≤5) (rankNonneg : 0≤rank) (even : slack%2=0)
    (big : a=14) (unit : a≤cut) : slack=4 ∧ rank≤1 := by omega

end BergeFulkersonRound106
