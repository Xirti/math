import Lean

namespace BergeFulkerson.Round32

theorem internal_edge_budget (degree leaves center internal cross : Nat)
    (partSizes : center = leaves + 2)
    (leafDegrees : cross = leaves * degree)
    (centerDegrees : 2 * internal + cross = center * degree) :
    internal = degree := by
  rw [partSizes, Nat.add_mul, ← leafDegrees] at centerDegrees
  omega

theorem star_matching_support_budget
    (degree leaves vertices edgeTypes support : Nat)
    (order : vertices = 2 * leaves + 2)
    (edgeBudget : edgeTypes ≤ 3 * leaves + degree)
    (rankBudget : support + vertices ≤ edgeTypes + 1) :
    support + 1 ≤ degree + leaves := by
  omega

theorem twelve_vertex_kernel_weight_budget (degree support : Nat)
    (estimate : support ≤ degree + 4) (minimumDegree : 4 ≤ degree) :
    support ≤ 2 * degree := by
  omega

theorem large_degree_has_strict_budget (degree support : Nat)
    (estimate : support ≤ degree + 4) (minimumDegree : 5 ≤ degree) :
    support < 2 * degree := by
  omega

theorem four_independent_ports_leave_only_one_extra_slot
    (degree edgeTypes support : Nat)
    (edgeBudget : edgeTypes ≤ 12 + 2 * degree)
    (rankBudget : support + 12 ≤ edgeTypes + 1) :
    support ≤ 2 * degree + 1 := by
  omega

theorem positive_weight_fixes_an_integral_zero_one_coordinate
    (normalization onWeight offWeight entryWeight : Nat) (entry target : Bool)
    (total : onWeight + offWeight = normalization)
    (value : onWeight = if target then normalization else 0)
    (positive : 0 < entryWeight)
    (entryBound : entryWeight ≤ if entry then onWeight else offWeight) :
    entry = target := by
  cases entry <;> cases target <;> simp_all <;> omega

theorem five_crossing_weight_bound (degree numerator denominator : Nat)
    (load : degree * denominator + 4 * (degree * numerator) ≤
      degree * denominator + 2 * denominator) :
    2 * (degree * numerator) ≤ denominator := by
  omega

theorem divisible_if_uniform_scale_is_integral (factor copies : Nat)
    (integral : factor ∣ (factor + 1) * copies) :
    factor ∣ copies := by
  rw [Nat.add_mul, Nat.one_mul] at integral
  have multiple : factor ∣ factor * copies := ⟨copies, rfl⟩
  exact (Nat.dvd_add_iff_right multiple).mpr integral

private theorem capped_sum (weights : List Nat) (cap : Nat)
    (capped : ∀ weight ∈ weights, weight ≤ cap) :
    weights.sum ≤ weights.length * cap := by
  induction weights with
  | nil => simp
  | cons head tail ih =>
    have headBound := capped head (by simp)
    have tailBound := ih (fun weight mem => capped weight (by simp [mem]))
    simp only [List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

theorem full_budget_forces_equal_weights (weights : List Nat) (cap : Nat)
    (capped : ∀ weight ∈ weights, weight ≤ cap)
    (budget : weights.sum = weights.length * cap) :
    ∀ weight ∈ weights, weight = cap := by
  induction weights with
  | nil => simp
  | cons head tail ih =>
    have headBound := capped head (by simp)
    have tailCap : ∀ weight ∈ tail, weight ≤ cap :=
      fun weight mem => capped weight (by simp [mem])
    have tailBound := capped_sum tail cap tailCap
    simp only [List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul] at budget
    have headEq : head = cap := by omega
    have tailEq : tail.sum = tail.length * cap := by omega
    intro weight mem
    rcases List.mem_cons.mp mem with equal | inTail
    · exact equal.trans headEq
    · exact ih tailCap tailEq weight inTail

end BergeFulkerson.Round32
