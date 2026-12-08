import Lean

namespace BergeFulkerson.Round33

theorem bad_weight_is_strictly_below_the_uniform_unit
    (slack scaledWeight normalization : Nat) (positive : 0 < normalization)
    (budget : (slack + 1) * scaledWeight ≤ slack * normalization) :
    scaledWeight < normalization := by
  apply Nat.lt_of_not_ge
  intro notBelow
  have scaledOrder := Nat.mul_le_mul_left slack notBelow
  rw [Nat.add_mul, Nat.one_mul] at budget
  omega

theorem positive_support_budget_controls_degree
    (degree support internalTypes crossTypes vertices : Nat)
    (rankBudget : support + vertices ≤ crossTypes + internalTypes + 1)
    (positiveComplement : degree + internalTypes ≤ support) :
    degree + vertices ≤ crossTypes + 1 := by
  omega

theorem star_kernel_degree_bound
    (degree support internalTypes : Nat)
    (rankBudget : support ≤ internalTypes + 5)
    (positiveComplement : degree + internalTypes ≤ support) :
    degree ≤ 5 := by
  omega

theorem r5_forces_full_budget
    (support internalTypes crossTypes : Nat)
    (crossBudget : crossTypes ≤ 18)
    (rankBudget : support + 14 ≤ crossTypes + internalTypes + 1)
    (positiveComplement : 5 + internalTypes ≤ support) :
    support = internalTypes + 5 ∧ crossTypes = 18 := by
  omega

theorem an_inner_type_occurs_at_most_three_times
    (occurrences copies scaledComplement : Nat)
    (actualCount : occurrences = copies + 1)
    (complementCount : scaledComplement = 3)
    (perSlot : occurrences ≤ scaledComplement) :
    copies ≤ 2 := by
  omega

theorem lower_and_upper_end_of_a_single_inner_type (first second : Nat)
    (scaledSum : first + second = 3) (firstCap : first ≤ 2) (secondCap : second ≤ 2) :
    1 ≤ first ∧ 1 ≤ second := by
  omega

theorem three_slots_at_an_extreme
    (a b c : Nat) (minA : 1 ≤ a) (minB : 1 ≤ b) (minC : 1 ≤ c)
    (maxA : a ≤ 2) (maxB : b ≤ 2) (maxC : c ≤ 2) :
    (a + b + c = 3 → a = 1 ∧ b = 1 ∧ c = 1) ∧
    (a + b + c = 6 → a = 2 ∧ b = 2 ∧ c = 2) := by
  omega

theorem four_regular_residual_identities (original high low residual : Nat)
    (weighted : 3 * original = 2 * high + low)
    (average : 2 * residual = original + low) :
    2 * original = high + residual ∧ 3 * residual = high + 2 * low := by
  omega

theorem average_has_no_small_nontrivial_odd_cut (original low residual : Nat)
    (originalOddCut : 7 ≤ original) (lowOddCut : 3 ≤ low)
    (average : 2 * residual = original + low) (even : residual % 2 = 0) :
    6 ≤ residual := by
  omega

theorem three_signed_columns_agree_at_a_nonzero_integer_average
    (first second third average : Int)
    (rangeA : -1 ≤ first ∧ first ≤ 1)
    (rangeB : -1 ≤ second ∧ second ≤ 1)
    (rangeC : -1 ≤ third ∧ third ≤ 1)
    (sum : first + second + third = 3 * average)
    (nonzero : average ≠ 0) :
    first = average ∧ second = average ∧ third = average := by
  omega

end BergeFulkerson.Round33
