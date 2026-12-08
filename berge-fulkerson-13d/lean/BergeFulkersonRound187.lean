import Lean

namespace BergeFulkersonRound187

theorem twoBlocksGiveIndependentPairCoordinates (s t : Int)
    (first : s + t = 0) (second : s - t = 0) :
    s = 0 ∧ t = 0 := by
  omega

theorem largerPartMustBeOmitted (omitted : Int)
    (heavyOrthogonal : 1 - omitted = 0) :
    omitted = 1 := by
  omega

theorem unbalancedStarCannotHaveOrthogonalHeavyRow (omitted : Int)
    (allowed : omitted = -1 ∨ omitted = 1)
    (heavyOrthogonal : 3 - omitted = 0) :
    False := by
  omega

theorem atMostTwoTrianglesBeforeRank (triangles stretches triples labels : Nat)
    (stretch : 1 ≤ stretches)
    (vertexBudget : triangles + stretches + triples ≤ 5)
    (labelEq : labels + triangles = 6 + triples) (atLeastFive : 5 ≤ labels) :
    triangles ≤ 2 := by
  omega

theorem twoTrianglesAllowFiveOrSixLabels (stretches triples labels : Nat)
    (stretch : 1 ≤ stretches)
    (vertexBudget : 2 + stretches + triples ≤ 5)
    (labelEq : labels + 2 = 6 + triples) (atLeastFive : 5 ≤ labels) :
    (triples = 1 ∧ labels = 5) ∨ (triples = 2 ∧ labels = 6) := by
  omega

theorem fiveIndependentLabelsExcludeTriples (triangles triples rank : Nat)
    (budget : 5 + triangles = 6 + triples)
    (fiveRank : rank = 5) (rankBudget : rank + triples ≤ 5) :
    triangles = 1 ∧ triples = 0 := by
  omega

theorem commonLabelsGiveNarrowEvenCut (first second shared boundary : Nat)
    (firstBoundary : first = 4) (secondBoundary : second = 4)
    (sharedLabels : shared = 2) (accounting : boundary + 2 * shared = first + second) :
    boundary = 4 := by
  omega

theorem sameSignedErrorImpliesCapacity (b c ell edge : Int)
    (bNonneg : 0 ≤ b) (cPositive : 1 ≤ c) (ellPositive : 1 ≤ ell)
    (edgeBinary : edge = 0 ∨ edge = 1)
    (identity : 2 * edge = b + c * ell) :
    edge = 1 ∧ c ≤ 2 := by
  have excess : 0 ≤ c * (ell - 1) :=
    Int.mul_nonneg (by omega) (by omega)
  rw [Int.mul_sub, Int.mul_one] at excess
  omega

theorem threeOrFourBlocksForceNoTriangle (triangles triples labels : Nat)
    (many : triples = 3 ∨ triples = 4)
    (budget : labels + triangles = 6 + triples)
    (threeLower : triples = 3 → 9 ≤ labels)
    (fourLower : triples = 4 → 10 ≤ labels) :
    triangles = 0 := by
  rcases many with h | h
  · have := threeLower h
    omega
  · have := fourLower h
    omega

theorem magnitudeTwoSaturates (b ell edge : Int)
    (bNonneg : 0 ≤ b) (ellPositive : 1 ≤ ell)
    (edgeBound : edge ≤ 1) (identity : 2 * edge = b + 2 * ell) :
    ell = 1 ∧ b = 0 ∧ edge = 1 := by
  omega

theorem crossingLabelFixesTrianglePrimitiveStep (tau c : Int)
    (tauPos : 1 ≤ tau) (cPos : 1 ≤ c) (boundary : tau * c = 1) :
    tau = 1 ∧ c = 1 := by
  have first := Int.mul_nonneg (by omega : 0 ≤ tau - 1) (by omega : 0 ≤ c)
  have second := Int.mul_nonneg (by omega : 0 ≤ tau) (by omega : 0 ≤ c - 1)
  rw [Int.sub_mul, Int.one_mul] at first
  rw [Int.mul_sub, Int.mul_one] at second
  omega

end BergeFulkersonRound187
