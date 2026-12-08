import Lean

namespace BergeFulkersonRound86

-- All coefficients have been scaled by a common positive denominator.
theorem complementCutBudget (r d s h u c b a scale beta rest : Int)
    (commonDegrees : s = r + d)
    (integerCut : c + b = s + 2 * h + 2 * u)
    (failedPeel : c ≤ r + 2 * h - 2)
    (complementCut : scale * b = d * scale + 2 * (h * a) + 2 * rest)
    (otherExcess : rest ≤ beta * u)
    (betaNonnegative : 0 ≤ beta) :
    (scale - beta) * (b - d - 2) ≤ 2 * (h * a - scale) := by
  have count : 2 * u ≤ b - d - 2 := by omega
  have bound := Int.mul_le_mul_of_nonneg_left count betaNonnegative
  rw [← Int.mul_assoc, Int.mul_comm beta 2, Int.mul_assoc] at bound
  -- Normalize the scaled cut equation and the desired bound.
  rw [Int.sub_mul, Int.mul_sub scale, Int.mul_sub scale,
    Int.mul_comm scale d, Int.mul_comm scale 2]
  omega

theorem smallComplementRulesOutCut (d s h a scale beta t : Int)
    (coefficientNonnegative : 0 ≤ a) (strictMaximum : beta < scale)
    (positiveSurplus : 0 < t) (maximumBudget : beta + (s - 1) * a ≤ d * scale)
    (supportCount : (d - 1) * h ≤ s - 1)
    (cutBudget : (scale - beta) * t ≤ 2 * (h * a - scale))
    (largeSurplus : 2 < (d - 1) * t) : False := by
  have bound := Int.mul_le_mul_of_nonneg_right supportCount coefficientNonnegative
  have termBound : (d - 1) * (h * a - scale) ≤ scale - beta := by
    calc
      _ = ((d - 1) * h) * a - (d - 1) * scale := by
        rw [Int.mul_sub, Int.mul_assoc]
      _ ≤ (s - 1) * a - (d - 1) * scale := by omega
      _ ≤ scale - beta := by
        rw [Int.sub_mul d 1 scale, Int.one_mul]
        omega
  have productPositive := Int.mul_pos (show 0 < scale - beta by omega) positiveSurplus
  have deficitPositive : 0 < h * a - scale := by omega
  have lift := Int.mul_le_mul_of_nonneg_right termBound (show 0 ≤ t by omega)
  have strict := Int.mul_lt_mul_of_pos_right largeSurplus deficitPositive
  rw [Int.mul_assoc, Int.mul_comm t (h * a - scale), ← Int.mul_assoc] at strict
  omega

theorem topDegreeCut (r s n h b : Int)
    (rank : s = r + 3) (smallShore : 4 * h + 2 ≤ n)
    (order : n ≤ 2 * (r + 3)) (largeCrossing : 3 ≤ h)
    (supportLoad : 2 * h + 1 ≤ b) :
    (3 - 1) * h ≤ s - 1 ∧ 0 < b - 3 - 2 ∧ 2 < (3 - 1) * (b - 3 - 2) := by
  omega

theorem strictCoefficientOccurrence (h a scale count : Int)
    (nonnegative : 0 ≤ a) (threshold : scale < h * a)
    (marginal : count * a ≤ scale) :
    count ≤ h - 1 := by
  by_cases order : h ≤ count
  · have bound := Int.mul_le_mul_of_nonneg_right order nonnegative
    omega
  · omega

theorem oddDegreeInnerEdge (k h outer₁ outer₂ inner : Int)
    (cutBound : h ≤ k + 1)
    (bound₁ : outer₁ ≤ h - 2) (bound₂ : outer₂ ≤ h - 2)
    (vertexDegree : outer₁ + outer₂ + inner = 2 * k + 1) :
    3 ≤ inner := by
  omega

theorem degreeSevenCut (h b : Int) (crossingPossible : 3 ≤ h) (rankBound : h ≤ 4)
    (supportLoad : 2 * h + 1 ≤ b) :
    h = 4 ∨ ((4 - 1) * h ≤ 11 - 1 ∧ 0 < b - 4 - 2 ∧
      2 < (4 - 1) * (b - 4 - 2)) := by
  omega

end BergeFulkersonRound86
