import Lean

namespace BergeFulkersonRound125

theorem exhaustedAtHalf (numerator denominator weight uses : Nat)
    (ratio : 0 < numerator ∧ numerator < denominator)
    (positive : 1 ≤ weight) (rowCount : uses ≤ 2)
    (exhaustion : denominator * weight = numerator * uses) :
    weight = 1 ∧ uses = 2 ∧ denominator = 2 * numerator := by
  have lower := Nat.mul_le_mul_left denominator positive
  have upper := Nat.mul_le_mul_left numerator rowCount
  simp only [Nat.mul_one, Nat.mul_comm numerator 2] at lower upper
  have exactUses : uses = 2 := by
    by_cases small : uses ≤ 1
    · have h := Nat.mul_le_mul_left numerator small
      simp only [Nat.mul_one] at h
      omega
    · omega
  have exactWeight : weight = 1 := by
    by_cases large : 2 ≤ weight
    · have h := Nat.mul_le_mul_left denominator large
      simp only [Nat.mul_comm denominator 2] at h
      omega
    · omega
  rw [exactWeight, exactUses, Nat.mul_one, Nat.mul_comm numerator 2] at exhaustion
  exact ⟨exactWeight, exactUses, exhaustion⟩

theorem splitCoordinatesRequireSameSide
    (left right coordinate outLeft outRight : Int)
    (factors : 0 < left ∧ 0 < right)
    (first : outLeft = left * coordinate) (second : outRight = right * coordinate)
    (oneActive : 0 < outLeft) (otherTight : outRight = 0) : False := by
  have coordinateZero : coordinate = 0 := by
    rw [otherTight] at second
    rcases Int.mul_eq_zero.mp second.symm with h | h
    · omega
    · exact h
  rw [coordinateZero, Int.mul_zero] at first
  omega

theorem cycleBitsPropagate (n : Nat) (selected : Nat → Nat)
    (values : ∀ i, i < n → selected i ≤ 1)
    (evenDegree : ∀ i, i + 1 < n → (selected i + selected (i + 1)) % 2 = 0) :
    ∀ i, i < n → selected i = selected 0 := by
  intro i
  induction i with
  | zero => intro _; rfl
  | succ i ih =>
    intro hi
    have previous : i < n := by omega
    have bit₀ := values i previous
    have bit₁ := values (i + 1) hi
    have parity := evenDegree i hi
    rw [← ih previous]
    omega

theorem bipartiteDensityBound (edges vertices components defect quotientOrder : Int)
    (rankLower : edges - vertices + components + 1 - defect ≤ quotientOrder)
    (degreeLower : 4 * quotientOrder ≤ 2 * edges) :
    edges ≤ 2 * (vertices - components - 1 + defect) := by omega

theorem k33RequiresRankDefect (defect quotientOrder : Int)
    (rankLower : 5 - defect ≤ quotientOrder)
    (degreeLower : 4 * quotientOrder ≤ 18) :
    1 ≤ defect := by omega

theorem pairGraphHasLowDegree (vertices edges : Int)
    (edgeBound : edges ≤ 4 * vertices - 8)
    (degreeLower : 8 * vertices ≤ 2 * edges) : False := by omega

end BergeFulkersonRound125
