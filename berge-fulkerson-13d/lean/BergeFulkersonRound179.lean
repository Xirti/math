import Lean

namespace BergeFulkersonRound179

theorem closedEvenShoreMass (degree cut zero useLeft useRight coefficient : Int)
    (twiceCrossing : 2*(degree-zero) ≤ cut)
    (zeroRowCapacity : zero+coefficient ≤ useLeft+useRight)
    (forced : 1 < coefficient) :
    2*degree-cut < 2*(useLeft+useRight-1) := by omega

theorem exteriorClosedShoreWidth (r t d hT : Nat)
    (degreeBound : r≤14) (strictCut : 1≤hT)
    (minimumExterior : 2*d+2≤t)
    (missedExterior : t+2*hT+3≤r) :
    2*t+2*d≤2*r-4 := by omega

theorem residualClosedShore (r w hC hT t k : Nat)
    (width : w+2*(t+k)=2*r+2*hC+2*hT)
    (forced : 2*(t+k)≤2*hC+3) :
    t+k≤hC+1 ∧ 2*r+2*hC+2*hT=w+2*(t+k) := by omega

theorem finalThirteenDegreeProfiles (hS hC d t k : Nat)
    (hs : hS≤5) (halfWidthDifference : hS=hC+d)
    (strictDifference : 1≤d) (minimumExterior : 2*d+2≤t)
    (residualConstraint : t+k≤hC+1) :
    d=1 ∧
      ((hS=4 ∧ hC=3 ∧ t+k=4) ∨ (hS=5 ∧ hC=4 ∧ (t+k=4 ∨ t+k=5))) := by
  omega

theorem newWideCutSafeForUnit (h qN qK : Int)
    (atLeastTwo : 2≤h) (nOdd : qN%2=1) (kOdd : qK%2=1)
    (kPositive : 1≤qK) (packing : qN+qK≤14+2*h)
    (previous : 3*(qN-1)≤14*h)
    (oldTight : (h=3 ∧ qN=15) → qK=1) :
    6*(qN-1)+(qK-1)≤28*h := by
  by_cases two : h=2
  · omega
  by_cases three : h=3
  · by_cases tight : qN=15
    · have one := oldTight ⟨three, tight⟩
      omega
    · omega
  by_cases four : h=4
  · omega
  · omega

theorem newNarrowCutBlockers (qN qK : Int)
    (nOdd : qN%2=1) (kOdd : qK%2=1)
    (previous : 3*(qN-1)≤14) (packing : qN+qK≤16)
    (blocked : 28<6*(qN-1)+(qK-1)) :
    qN=5 ∧ (qK=7 ∨ qK=9 ∨ qK=11) := by omega

theorem smallInsertionBudget (h qN qK : Int)
    (nontrivial : 1≤h) (nOdd : qN%2=1) (kOdd : qK%2=1)
    (kPositive : 1≤qK) (packing : qN+qK≤14+2*h)
    (previous : 3*(qN-1)≤14*h)
    (oldTight : (h=3 ∧ qN=15) → qK=1) :
    18*(qN-1)+(qK-1)≤84*h := by
  by_cases one : h=1
  · omega
  by_cases two : h=2
  · omega
  by_cases three : h=3
  · by_cases tight : qN=15
    · have one := oldTight ⟨three, tight⟩
      omega
    · omega
  by_cases four : h=4
  · omega
  · omega

theorem refinedEvenShoreContradiction (alpha beta zero : Int)
    (scales : alpha+3*beta=21)
    (lower : 42-alpha+2*beta≤zero)
    (upper : zero<63-2*alpha-beta) : False := by omega

theorem unitFractionResidueShapes (w b excess : Nat)
    (residueLower : 3≤w) (residueUpper : w≤4)
    (halfBound : 2*w≤b) (count : b=w+excess) (excessBound : excess≤4)
    (noSeven : b≠7) :
    (b=6 ∧ w=3) ∨ (b=8 ∧ w=4) := by omega

theorem degreeFourCapDimension (root child labels : Nat)
    (costlyRoot : 6≤root)
    (costlyChild : (7≤child ∧ labels≤4) ∨ labels+3≤child) :
    labels+9≤root+child := by omega

theorem saturatedSingleBridgeCrossings (c p : Nat)
    (cOdd : c%2=1) (pOdd : p%2=1) (saturation : 3*c+p=10)
    (notTightInOriginal : c+p≥6) :
    c=1 ∧ p=7 := by omega

private def internalBlockOrders : Nat → List (List Nat)
  | 0 => [[]]
  | n+1 => [2,4,6].flatMap fun first =>
      (internalBlockOrders n).map fun tail => first :: tail

private def bridgePathOrders : List (List Nat × Nat) :=
  [7,9,11,13].flatMap fun first =>
    ([7,9,11,13].filter (fun order => first ≤ order)).flatMap fun last =>
      (List.range 4).flatMap fun count =>
        (internalBlockOrders count).flatMap fun middle =>
          ([0,4,6].filter (fun order => first+last+middle.sum+order ≤ 20)).map fun outside =>
            (first :: middle ++ [last], outside)

theorem bridgePathLedger :
    bridgePathOrders =
      [([7,7],0), ([7,7],4), ([7,7],6), ([7,2,7],0), ([7,2,7],4),
       ([7,4,7],0), ([7,6,7],0), ([7,2,2,7],0), ([7,2,4,7],0),
       ([7,4,2,7],0), ([7,2,2,2,7],0), ([7,9],0), ([7,9],4),
       ([7,2,9],0), ([7,4,9],0), ([7,2,2,9],0), ([7,11],0),
       ([7,2,11],0), ([7,13],0), ([9,9],0), ([9,2,9],0), ([9,11],0)] := by
  native_decide

private def degreeFourteenCutLedger : List (Nat × Nat × Nat × Nat) :=
  [3,6,8].flatMap fun m =>
    [1,2,3,4].flatMap fun h =>
      (List.range 22).flatMap fun q =>
        ((List.range 22).filter fun p =>
          decide (q%2=1 ∧ p%2=1 ∧ q+p≤14+2*h ∧
            m*(q-1)≤4*h*(m+1) ∧ (m*(q-1)=4*h*(m+1) → p=1))).map fun p =>
          (m,h,q,p)

theorem degreeFourteenMixedBlockers :
    degreeFourteenCutLedger.filter
      (fun (m,h,q,p) => 4*h*(m+1)<m*(q-1)+(p-1)) =
      [(3,1,3,13), (3,1,5,7), (3,1,5,9), (3,1,5,11), (3,2,11,5), (3,2,11,7),
       (6,1,5,7), (6,1,5,9), (6,1,5,11), (8,1,5,7), (8,1,5,9), (8,1,5,11)] := by
  native_decide

theorem degreeFourteenSmallTrial :
    degreeFourteenCutLedger.all
      (fun (m,h,q,p) => 3*m*(q-1)+(p-1)≤12*h*(m+1)) = true := by
  native_decide

theorem degreeFourteenWideCut (m h : Nat)
    (atLeastFive : 5≤h) (ratios : m=3 ∨ m=6 ∨ m=8) :
    m*(12+2*h)≤4*h*(m+1) ∧ 3*m*(12+2*h)≤12*h*(m+1) := by
  rcases ratios with three | six | eight
  · subst m
    omega
  · subst m
    omega
  · subst m
    omega

end BergeFulkersonRound179
