import Lean

namespace BergeFulkerson.Round2

theorem parity_erasure_capacity (buffer parity erased half : Int)
    (hparity : 0 ≤ parity ∧ parity ≤ 1) (herased : 0 ≤ erased ∧ erased ≤ parity) :
    0 ≤ 2 * buffer + parity - erased + 2 * half ↔ -buffer ≤ half := by
  omega

theorem parity_erasure_remainder (buffer parity erased half : Int)
    (hparity : 0 ≤ parity ∧ parity ≤ 1) (herased : 0 ≤ erased ∧ erased ≤ parity) :
    (2 * buffer + parity - erased + 2 * half) % 2 = parity - erased := by
  omega

theorem trade_lower_from_cover (repaired created trade side : Int)
    (createdNonneg : 0 ≤ created) (improves : created < repaired)
    (repairBound : repaired ≤ trade)
    (cover : (repaired - created) * side ≤ repaired * (trade - created)) :
    side ≤ repaired * (trade - repaired + 1) := by
  have gap : 1 ≤ repaired - created := by omega
  have productNonneg : 0 ≤ repaired * (trade - repaired) :=
    Int.mul_nonneg (by omega) (by omega)
  have extra :
      repaired * (trade - repaired) ≤
        (repaired - created) * (repaired * (trade - repaired)) := by
    simpa using Int.mul_le_mul_of_nonneg_right gap productNonneg
  have scaled : (repaired - created) * side ≤
      (repaired - created) * (repaired * (trade - repaired + 1)) := calc
    (repaired - created) * side ≤ repaired * (trade - created) := cover
    _ = (repaired - created) * repaired + repaired * (trade - repaired) := by
      simp only [Int.mul_sub, Int.sub_mul]
      rw [Int.mul_comm created repaired]
      omega
    _ ≤ (repaired - created) * repaired +
        (repaired - created) * (repaired * (trade - repaired)) :=
      Int.add_le_add_left extra _
    _ = (repaired - created) * (repaired * (trade - repaired + 1)) := by
      simp only [Int.mul_add, Int.mul_one]
      omega
  by_cases result : side ≤ repaired * (trade - repaired + 1)
  · exact result
  · have contrary := Int.mul_lt_mul_of_pos_left
      (show repaired * (trade - repaired + 1) < side by omega)
      (show 0 < repaired - created by omega)
    omega

private theorem sum_intervals (R : Nat → Prop) (zero : R 0)
    (closed : ∀ {a b : Nat}, R a → R b → R (a + b)) (start width : Nat)
    (interval : ∀ j ≤ width, R (start + j)) (q : Nat) :
    ∀ j ≤ q * width, R (q * start + j) := by
  induction q with
  | zero =>
    intro j hj
    have : j = 0 := by simpa using hj
    simpa [this] using zero
  | succ q ih =>
    intro j hj
    obtain ⟨tail, head, htail, hhead, hsum⟩ :
        ∃ tail head, tail ≤ q * width ∧ head ≤ width ∧ j = tail + head := by
      rw [Nat.succ_mul] at hj
      by_cases h : j ≤ width
      · exact ⟨0, j, by omega, h, by omega⟩
      · exact ⟨j - width, width, by omega, by omega, by omega⟩
    have combined := closed (ih tail htail) (interval head hhead)
    rw [Nat.succ_mul, hsum]
    have regroup : q * start + start + (tail + head) =
        (q * start + tail) + (start + head) := by omega
    rw [regroup]
    exact combined

theorem conductor_of_interval (R : Nat → Prop) (zero : R 0)
    (closed : ∀ {a b : Nat}, R a → R b → R (a + b))
    (reserve denominator : Nat) (hReserve : 0 < reserve) (hDenom : 0 < denominator)
    (interval : ∀ j ≤ denominator, R (reserve * denominator + j))
    (k : Nat) (hk : reserve * (reserve * denominator) ≤ k) : R k := by
  let start := reserve * denominator
  have hStart : 0 < start := Nat.mul_pos hReserve hDenom
  have hq : reserve ≤ k / start := (Nat.le_div_iff_mul_le hStart).2 hk
  have hr : k % start < start := Nat.mod_lt k hStart
  have bound : start ≤ (k / start) * denominator := Nat.mul_le_mul_right denominator hq
  have hmem := sum_intervals R zero closed start denominator interval
    (k / start) (k % start) (by omega)
  rw [Nat.mul_comm (k / start), Nat.add_comm, Nat.mod_add_div] at hmem
  exact hmem

end BergeFulkerson.Round2
