import Lean

namespace BergeFulkersonRound93

theorem weakLink (a b c d : Nat)
    (different : ¬ ((a = c ∧ b = d) ∨ (a = d ∧ b = c))) :
    ∃ pick, (pick = c ∨ pick = d) ∧
      ∀ previous, (previous = a ∨ previous = b) →
        (previous = c ∨ previous = d) → pick = previous := by
  by_cases common : c = a ∨ c = b
  · refine ⟨c, Or.inl rfl, ?_⟩
    intro previous source target
    omega
  · refine ⟨d, Or.inr rfl, ?_⟩
    intro previous source target
    omega

theorem spokeOccupancy (r slots : Nat)
    (degree : 2 ≤ r) (fourOccupied : slots + 4 = 2 * r) :
    slots = 2 * (r - 2) := by
  omega

theorem oddFactorCriticalBudget (barrier oddParts surplus inside toEven : Nat)
    (deficient : barrier + 2 ≤ oddParts)
    (sameParity : barrier % 2 = oddParts % 2)
    (realCapacity : 3 * oddParts + surplus + 2 * inside + toEven = 3 * barrier + 10) :
    oddParts = barrier + 2 ∧ surplus + 2 * inside + toEven = 4 := by
  omega

theorem uniqueEvenComponent (vertices surplus inside : Nat)
    (nonemptyEven : 2 ≤ vertices)
    (budget : surplus + 2 * inside + (vertices + 2) = 4) :
    vertices = 2 ∧ surplus = 0 ∧ inside = 0 := by
  omega

theorem minimalShoreBudget (nontrivial surplus inside toEven : Nat)
    (nonempty : 1 ≤ nontrivial) (cost : 4 * nontrivial ≤ surplus)
    (budget : surplus + 2 * inside + toEven = 4) :
    nontrivial = 1 ∧ surplus = 4 ∧ inside = 0 ∧ toEven = 0 := by
  omega

private def shoreEdges : List (Nat × Nat) :=
  [(5, 0), (5, 1), (5, 4), (6, 2), (6, 3), (6, 4), (0, 2), (1, 3)]

private def hostEdges : List (Nat × Nat) :=
  shoreEdges ++
    ((List.range 5).map fun i => (7 + i, 7 + (i + 1) % 5)) ++
    ((List.range 5).map fun i => (i, 7 + i))

private def cutSize (edges : List (Nat × Nat)) (shore : Nat) : Nat :=
  (edges.filter fun (u, v) => shore.testBit u != shore.testBit v).length

private def largeShoresPass : Bool :=
  (List.range (2 ^ 12)).all fun shore =>
    let size := ((List.range 12).filter shore.testBit).length
    if 5 ≤ size && size ≤ 7 then cutSize hostEdges shore ≥ 5 else true

theorem twelveVertexLargeCutCertificate : largeShoresPass = true := by
  native_decide

private def badRemainder : List (Nat × Nat) :=
  let once := (shoreEdges.filter fun e => e != (5, 0) && e != (6, 2)) ++
    [(0, 7), (2, 7)]
  once ++ once

theorem repeatedOmissionSeparatesTriangle :
    cutSize badRemainder (1 + 2 ^ 2 + 2 ^ 7) = 0 := by
  native_decide

end BergeFulkersonRound93
