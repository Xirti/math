import Lean

namespace BergeFulkersonRound110

theorem residualNonneg (large anchors other triple single : Int)
    (largeNonneg : 0 ≤ large)
    (anchorsBounds : 0 ≤ anchors ∧ anchors ≤ 2)
    (otherBounds : 0 ≤ other ∧ other ≤ 2)
    (tripleBounds : 0 ≤ triple ∧ triple ≤ 1)
    (singleBounds : 0 ≤ single ∧ single ≤ 1)
    (identity : 3*single = large - 4*anchors - other + 5*triple) :
    0 ≤ anchors+single-triple ∧ 0 ≤ 2*anchors+other-triple := by omega

theorem originalTargetFromTwoFactor (x large anchors other triple single factor : Int)
    (cover : 3*x = 2*large+anchors+other+triple)
    (identity : 3*single = large-4*anchors-other+5*triple)
    (factorDef : factor = anchors+single-triple) :
    x = large+anchors+single-2*factor := by omega

theorem oddCutObstruction (large anchors other triple single : Int)
    (largeNonneg : 0 ≤ large) (anchorsNonneg : 0 ≤ anchors)
    (otherNonneg : 0 ≤ other)
    (failedCut : 2*anchors+other < triple)
    (identity : 3*single = large - 4*anchors - other + 5*triple) :
    triple ≥ 2*anchors+other+1 ∧
    3*single ≥ large+6*anchors+4*other+5 ∧ 5 ≤ 2*single+1 := by omega

theorem normalizedFacetImpossible (large anchors other triple single xSlack : Int)
    (largeNonneg : 0 ≤ large) (anchorsNonneg : 0 ≤ anchors)
    (otherNonneg : 0 ≤ other)
    (failedCut : 2*anchors+other < triple)
    (identity : single = large - 4*anchors - other + 5*triple)
    (target : xSlack = 2*large+anchors+other+triple)
    (crossingBound : single ≤ 5) (support : 2*single+1 ≤ 2*xSlack+7) :
    False := by omega

theorem shortRelationCannotDivisible (k component : Int)
    (range : 0 ≤ k ∧ k ≤ 3) (componentRange : -2 ≤ component ∧ component ≤ 2)
    (divisible : ((k-1)*component)%3=0) :
    k=1 ∨ component=0 := by
  have cases : k=0 ∨ k=1 ∨ k=2 ∨ k=3 := by omega
  rcases cases with h | h | h | h <;> rw [h] at divisible ⊢ <;> omega

theorem trianglePositiveSupport (k count hit eps value : Int)
    (kNonneg : 0≤k) (countNonneg : 0≤count)
    (hitBounds : 0≤hit ∧ hit≤1) (epsRange : eps=0 ∨ eps=1)
    (capacity : value≤3)
    (ledger : value=3*k+count+4-3*eps+(3*eps-1)*hit) :
    k=0 ∧ (eps=0 → hit=1) := by
  rcases epsRange with h | h <;> rw [h] at ledger ⊢ <;> omega

theorem triangleNegativeSupport (large hit value : Int)
    (largeBound : large≤6) (hitNonneg : 0≤hit)
    (valueNonneg : 0≤value) (ledger : value=large-6-hit) :
    hit=0 := by omega

theorem intervalFacetImpossible (s anchors inner left right shift p xSlack : Int)
    (nonneg : 0≤s ∧ 0≤anchors ∧ 0≤inner ∧ 0≤left ∧ 0≤right)
    (order : right<left) (failed : 2*anchors+inner+1≤shift)
    (ledger : p=s-4*anchors-inner+2*(left+right)+3*shift)
    (target : xSlack=2*s+anchors+inner+left+right)
    (cap : p≤5) (support : 2*p+1≤2*xSlack+7) : False := by omega

theorem unitKernelComponent (positive negative : Int)
    (bounds : 0≤positive ∧ positive≤3 ∧ 0≤negative ∧ negative≤3)
    (divisible : (positive-negative)%3=0) :
    positive-negative=0 ∨ (positive=3 ∧ negative=0) ∨
      (positive=0 ∧ negative=3) := by omega

theorem cyclePortBudget (covered firstDegree secondDegree : Int)
    (eachPort : firstDegree≤2 ∧ secondDegree≤2)
    (sumBound : covered≤firstDegree+secondDegree) : covered≤4 := by omega

theorem offsetACross (k : Int) (smallRow : Int)
    (range : 0 ≤ k ∧ k ≤ 3)
    (candidateRow : smallRow=1 ∨ smallRow=3 ∨ smallRow=4)
    (outlet : 0=k-(if smallRow=1 then 3+k else 0)
        -(if smallRow=3 then 1 else 0)+(if smallRow=4 then 4+k else 0)) :
    k=1 ∧ smallRow=3 := by
  rcases candidateRow with h | h | h <;> simp [h] at outlet ⊢ <;> omega

theorem offsetBCross (k : Int) (smallRow : Int)
    (range : 0 ≤ k ∧ k ≤ 3)
    (candidateRow : smallRow=0 ∨ smallRow=2 ∨ smallRow=4)
    (outlet : 0=1-(if smallRow=0 then 4 else 0)
        -(if smallRow=2 then k else 0)+(if smallRow=4 then 4+k else 0)) :
    k=1 ∧ smallRow=2 := by
  rcases candidateRow with h | h | h <;> simp [h] at outlet ⊢ <;> omega

def oddGaps (n : Nat) (vertices : List Nat) : Bool :=
  match vertices with
  | [] => false
  | first :: tail =>
    ((first :: tail).zip (tail ++ [first+n])).all
      (fun (left, right) => left < right && (right-left)%2 == 1)

theorem inputAndResidualStates :
    ([[0,5,6,7,8], [0,1,2,3,4,9,10], [0,3,6],
      [0], [3], [2,3,6], [1,6,7], [4,5,8,9,10]] : List (List Nat)).all
      (oddGaps 11) = true := by decide

theorem threeCandidateStatesFail :
    ([[5,7,8], [1,2,4,9,10], [0,1,2,4,5,7,8,9,10]] :
      List (List Nat)).all (fun s => !oddGaps 11 s) = true := by decide

theorem residualPortSum :
    (List.range 11).all (fun v =>
      let rows : List (List Nat) := [[0], [3], [2,3,6], [1,6,7], [4,5,8,9,10]]
      (rows.filter (fun s => s.contains v)).length == (if v=3 ∨ v=6 then 2 else 1))
      = true := by decide

end BergeFulkersonRound110
