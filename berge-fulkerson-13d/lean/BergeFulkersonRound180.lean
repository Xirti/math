import Lean

namespace BergeFulkersonRound180

theorem tightOddUncrossing (degree left right diagonal : Int)
    (leftCut : degree ≤ left) (rightCut : degree ≤ right)
    (nonnegative : 0 ≤ diagonal)
    (cutIdentity : left + right + 2 * diagonal = 2 * degree) :
    left = degree ∧ right = degree ∧ diagonal = 0 := by
  omega

theorem smallerOddShore (shore difference : Nat)
    (newCrossings : 2 ≤ difference) (oddDifference : difference % 2 = 1)
    (proper : difference < shore) :
    3 ≤ difference ∧ difference < shore := by
  omega

theorem extractionForcesLargeCrossing (h denominator mass load : Nat)
    (nontrivial : 1 ≤ h) (subunitMass : mass < denominator)
    (allCrossingsSmall : load ≤ 4 * h * mass)
    (tight : load = 4 * h * denominator) :
    False := by
  have scalePositive : 0 < 4 * h := by omega
  have strictLoad := Nat.mul_lt_mul_of_pos_left subunitMass scalePositive
  omega

theorem insertableRetainerContradictsMaximum (mass increment maximum : Int)
    (maximumAttained : mass = maximum) (insertionPositive : 0 < increment)
    (newMassBound : mass + increment ≤ maximum) :
    False := by
  omega

theorem retainedOddCutBudget (cut : Nat)
    (retainsTwo : 2 ≤ cut) (oddCut : cut % 2 = 1) :
    3 ≤ cut := by
  omega

theorem singleSurplusObstruction (oldCut surplus : Nat)
    (oldOdd : oldCut % 2 = 1)
    (useOfSurplus : 1 ≤ surplus) (oldCapacity : 2 * surplus ≤ oldCut)
    (reducedCut : oldCut = surplus + 2) :
    oldCut = 3 ∧ surplus = 1 := by
  omega

theorem privateTripleCutUsesBothPorts (outside departures : Nat)
    (unsplitWidth : 6 ≤ outside) (ports : departures ≤ 2)
    (change : 6 + 2 * departures = outside + 4) :
    outside = 6 ∧ departures = 2 := by
  omega

theorem subdividedPetersenForestBudget (edges vertices cuts : Nat)
    (nonemptyForest : edges + 1 ≤ vertices)
    (atMostFourEdges : edges ≤ 4)
    (centerCount : cuts + vertices ≤ 2 * edges + 1) :
    cuts ≤ 4 := by
  omega

theorem repeatedSubdivisionNeedsFourPairs (pairs triples : Nat)
    (slots : 5 ≤ pairs + 1) (vertexBudget : pairs + triples ≤ 5) :
    4 ≤ pairs ∧ triples ≤ 1 := by
  omega

theorem triplePortBudget (triples crossing : Nat)
    (fourEdgeReduction : 6 ≤ crossing)
    (capacity : crossing + 2 * triples ≤ 12) :
    triples ≤ 3 := by
  omega

theorem threeTriplesForceTwoDistinctPaths (pairs paths centers tripleCenters : Nat)
    (vertexBudget : pairs + 3 ≤ 5) (pathBudget : paths ≤ pairs)
    (halfRows : centers = 5) (tripleBound : tripleCenters ≤ 1)
    (centerBudget : centers ≤ tripleCenters + pairs + paths) :
    pairs = 2 ∧ paths = 2 ∧ tripleCenters = 1 := by
  omega

end BergeFulkersonRound180
