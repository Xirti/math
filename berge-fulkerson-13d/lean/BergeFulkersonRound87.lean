import Lean

namespace BergeFulkersonRound87

theorem exposedOddCut (d q h b : Int)
    (complementLoad : b = d + 2 * (h - q))
    (matchingLoad : 2 * h + 1 ≤ b) :
    2 * q + 1 ≤ d := by
  omega

theorem globalPeelingBound (r s d q h : Int)
    (degreeNonnegative : 0 ≤ r) (sparsity : s = r + d)
    (belowOne : q < h) (average : r * h ≤ s * q) :
    r ≤ d * q := by
  have lower := Int.mul_le_mul_of_nonneg_left (show q + 1 ≤ h by omega) degreeNonnegative
  rw [Int.mul_add, Int.mul_one] at lower
  rw [sparsity, Int.add_mul] at average
  omega

theorem gapFiveFraction (r s d q h : Int)
    (degree : 6 ≤ r) (sparsity : s = r + d) (gap : d ≤ 5)
    (positive : 1 ≤ q) (belowOne : q < h) (load : 2 * q + 1 ≤ d)
    (average : r * h ≤ s * q) :
    q = 2 ∧ h = 3 ∧ d = 5 := by
  have hq : q = 1 ∨ q = 2 := by omega
  rcases hq with one | two
  · have lower := Int.mul_le_mul_of_nonneg_left (show 2 ≤ h by omega)
      (show 0 ≤ r by omega)
    rw [one, Int.mul_one] at average
    rw [Int.mul_comm r 2] at lower
    omega
  · have hThree : h = 3 := by
      apply Classical.byContradiction
      intro other
      have lower := Int.mul_le_mul_of_nonneg_left (show 4 ≤ h by omega)
        (show 0 ≤ r by omega)
      rw [two, Int.mul_comm s 2] at average
      rw [Int.mul_comm r 4] at lower
      omega
    omega

theorem sevenCutCounting (r light heavy edges : Int)
    (lower : 6 ≤ r) (upper : r ≤ 9)
    (lightBound : (2 * r - 5) * (10 - r) ≤ light)
    (heavyBound : (2 * r - 5) * (r - 3) ≤ 3 * heavy)
    (disjoint : light + heavy ≤ edges)
    (size : edges ≤ 3 * (r + 4)) :
    r = 9 ∧ edges = light + heavy := by
  have cases : r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 := by omega
  rcases cases with h6 | h7 | h8 | h9
  all_goals
    subst r
    omega

theorem gapFiveEqualityScale (a x y : Int) (original : 3 * x = 2 * a)
    (complement : 3 * y = a) : x = 2 * y := by
  omega

theorem degreeFiveUnitEdgeBudget (n t₄ t₅ light : Int)
    (degree₄ : 0 ≤ t₄) (degree₅ : 0 ≤ t₅)
    (vertexBudget : n + t₄ + 2 * t₅ = 20)
    (lightEnds : 2 * light ≤ 2 * n + t₄ + 3 * t₅) :
    light ≤ 20 ∧ (light = 20 → n = 20 ∧ t₄ = 0 ∧ t₅ = 0) := by
  omega

theorem degreeFiveResidualDegree (a k c w : Int)
    (total : a + k + c = 11)
    (scaled : w = 2 * c - 15 + 2 * a + k) : w = 7 - k := by
  omega

theorem degreeFourExposedCut (q h : Int)
    (rankBound : 2 * q + 1 ≤ 7) (positive : 0 < q) (belowOne : q < h)
    (cutCount : 2 * h + 1 ≤ 4 + 2 * q) :
    h = q + 1 ∧ (q = 1 ∨ q = 2 ∨ q = 3) := by
  omega

end BergeFulkersonRound87
