import Lean

namespace BergeFulkersonRound84

theorem exactCutBudget (r k s q internal prescribed oddExcess evenCuts total : Int)
    (vertexCount : total = r * (s + 2 * k) - 2 * internal)
    (componentCount : total = r * q + oddExcess + evenCuts) :
    r * (q - s - 2) + oddExcess + evenCuts + 2 * (internal - prescribed) =
      2 * (r * (k - 1) - prescribed) := by
  have double : r * (2 * k) = 2 * (r * k) := by
    rw [← Int.mul_assoc, Int.mul_comm r 2, Int.mul_assoc]
  simp only [Int.mul_add, Int.mul_sub, Int.mul_one, double] at *
  omega

theorem forestComplementGap (r k : Int) (fewer : k < r) :
    (2 * k - 1) * r - 2 * k < (r - 2) * (2 * k + 1) + 2 := by
  have double (a b : Int) : a * (2 * b) = 2 * (a * b) := by
    rw [← Int.mul_assoc, Int.mul_comm a 2, Int.mul_assoc]
  have doubleLeft : (2 * k) * r = 2 * (r * k) := by
    rw [Int.mul_comm (2 * k) r, double]
  simp only [Int.mul_add, Int.mul_one, Int.sub_mul, Int.one_mul, double, doubleLeft]
  omega

theorem largeIndependentSetCount (n k s q a : Int)
    (partition : n = 2 * k + s + q + 2 * a) (deficiency : s + 2 ≤ q) :
    n + 2 ≤ 2 * (q + a + k) := by
  omega

theorem pairForestRigid (r d a h y : Int)
    (degree : 3 ≤ r) (deficiency : 1 ≤ d) (growth : 0 ≤ a)
    (evenTrees : 0 ≤ h) (evenSize : h ≤ a) (internal : 0 ≤ y)
    (budget : r * (d - 1) + (r - 2) * a + h + y = r - 2) :
    d = 1 ∧ h = 0 ∧ ((a = 0 ∧ y = r - 2) ∨ (a = 1 ∧ y = 0)) := by
  have growthNonnegative := Int.mul_nonneg (show 0 ≤ r - 2 by omega) growth
  have deficiencyNonnegative := Int.mul_nonneg (show 0 ≤ r by omega)
    (show 0 ≤ d - 1 by omega)
  have oneDeficiency : d = 1 := by
    apply Classical.byContradiction
    intro other
    have extra := Int.mul_le_mul_of_nonneg_left (show 1 ≤ d - 1 by omega)
      (show 0 ≤ r by omega)
    rw [Int.mul_one] at extra
    omega
  have atMostOne : a ≤ 1 := by
    apply Classical.byContradiction
    intro other
    have extra := Int.mul_le_mul_of_nonneg_left (show 2 ≤ a by omega)
      (show 0 ≤ r - 2 by omega)
    rw [Int.mul_comm (r - 2) 2] at extra
    omega
  have cases : a = 0 ∨ a = 1 := by omega
  rcases cases with zero | one
  · simp only [oneDeficiency, Int.sub_self, Int.mul_zero, zero, Int.zero_add] at budget
    omega
  · simp only [oneDeficiency, Int.sub_self, Int.mul_zero, one, Int.mul_one,
      Int.zero_add] at budget
    omega

end BergeFulkersonRound84
