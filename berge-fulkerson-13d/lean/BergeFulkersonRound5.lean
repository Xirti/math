import Lean

namespace BergeFulkerson.Round5

theorem bridge_incidence (ports bridgeUse : Nat) (atMostOne : bridgeUse ≤ 1)
    (evenBlock : (ports + bridgeUse) % 2 = 0) : ports % 2 = bridgeUse := by
  omega

theorem remaining_color_occurrences_even (vertices exposed remaining parity : Nat)
    (vertexParity : vertices % 2 = parity) (exposureParity : exposed % 2 = parity)
    (count : exposed + remaining = vertices) : remaining % 2 = 0 := by
  omega

theorem remaining_pairs_even (vertices degree ports remaining parity : Nat)
    (vertexParity : vertices % 2 = parity)
    (portParity : ports % 2 = (degree * parity) % 2)
    (count : ports + remaining = degree * vertices) : remaining % 2 = 0 := by
  have productParity : (degree * vertices) % 2 = (degree * parity) % 2 := by
    calc
      _ = ((degree % 2) * (vertices % 2)) % 2 := Nat.mul_mod _ _ _
      _ = ((degree % 2) * (parity % 2)) % 2 := by
        have parityReduced : parity % 2 = parity := by
          rw [← vertexParity, Nat.mod_mod]
        rw [vertexParity, parityReduced]
      _ = _ := (Nat.mul_mod _ _ _).symm
  omega

private theorem weighted_constant_sum (labels : List Nat) (value : Nat → Nat)
    (constant : Nat) (equal : ∀ i ∈ labels, value i = constant) :
    (labels.map value).sum = labels.length * constant := by
  induction labels with
  | nil => simp
  | cons i tail inductionHypothesis =>
    have head := equal i (by simp)
    have sumTail := inductionHypothesis (fun j hj => equal j (by simp [hj]))
    simp [head, sumTail, Nat.succ_mul, Nat.add_comm]

theorem winding_period (period total last : Nat) (fan band pick : Nat → Nat)
    (radial : ∀ i < last, fan (i + 1) = fan i)
    (rim : ∀ i ≤ last, band i = fan i)
    (inRange : ∀ j < period, pick j ≤ last)
    (outer : ((List.range period).map (fun j => band (pick j))).sum = total) :
    period ∣ total := by
  have same : ∀ i ≤ last, fan i = fan 0 := by
    intro i
    induction i with
    | zero => simp
    | succ i previous =>
      intro bound
      exact (radial i (by omega)).trans (previous (by omega))
  have sumEquation :=
    weighted_constant_sum (List.range period) (fun j => band (pick j)) (fan 0) (by
      intro j membership
      have bound := inRange j (List.mem_range.mp membership)
      exact (rim _ bound).trans (same _ bound))
  exact ⟨fan 0, by simpa only [outer, List.length_range] using sumEquation⟩

theorem negative_cycle_forces_doubled_value (value offset : Int)
    (closedWalk : value = -value + offset) : 2 * value = offset := by
  omega

theorem unique_plan_width_bound (degree ports : Int) (degreeLower : 3 ≤ degree)
    (incidenceBound : ports * (2 * degree - 2) ≤ degree * (2 * degree - 1)) :
    ports ≤ degree := by
  by_cases bound : ports ≤ degree
  · exact bound
  · have tooMany : degree + 1 ≤ ports := by omega
    have factorNonnegative : 0 ≤ 2 * degree - 2 := by omega
    have compare := Int.mul_le_mul_of_nonneg_right tooMany factorNonnegative
    simp only [Int.add_mul, Int.mul_sub, Int.one_mul] at compare incidenceBound
    omega

theorem petersen_integer_base_plan_obstruction (copies singleSlots fullSlots : Int)
    (copiesOdd : copies % 2 = 1)
    (spokeCapacity : singleSlots + 5 * fullSlots = 5 * copies)
    (totalSlots : singleSlots + fullSlots = 3 * copies) : False := by
  omega

def propagate : List Bool → Bool → Bool
  | [], start => start
  | mismatch :: rest, start => propagate rest (if mismatch then !start else start)

theorem propagation_negates (mismatches : List Bool) (start : Bool) :
    propagate mismatches (!start) = !(propagate mismatches start) := by
  induction mismatches generalizing start with
  | nil => rfl
  | cons mismatch rest inductionHypothesis =>
    have negationCommutes :
        (if mismatch then !(!start) else !start) =
          !(if mismatch then !start else start) := by
      cases mismatch <;> rfl
    change propagate rest (if mismatch then !(!start) else !start) =
      !(propagate rest (if mismatch then !start else start))
    rw [negationCommutes, inductionHypothesis]

theorem alternating_cycle_consistent (mismatches : List Bool) :
    (∃ start, propagate mismatches start = start) ↔
      propagate mismatches false = false := by
  constructor
  · rintro ⟨start, closes⟩
    cases start with
    | false => exact closes
    | true =>
      have opposite := propagation_negates mismatches false
      change propagate mismatches true = !(propagate mismatches false) at opposite
      rw [closes] at opposite
      cases parity : propagate mismatches false with
      | false => rfl
      | true => simp [parity] at opposite
  · intro closes
    exact ⟨false, closes⟩

theorem signed_integer_rounding (value residue shift : Int) (nonzero : 0 < residue)
    (denominator : Int) (upper : residue < denominator) :
    2 * (-value - 1 + shift) + 1 = -(2 * value + 1) + 2 * shift ∧
    2 * (value + shift) + 1 = 2 * value + 1 + 2 * shift ∧
    0 < denominator - residue ∧ denominator - residue < denominator := by
  omega

end BergeFulkerson.Round5

