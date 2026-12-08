import Lean

namespace BergeFulkersonRound122

theorem weightedCoinSplits (capacity coin split : Int)
    (threshold : 2 * coin - 1 ≤ capacity) (bounds : 0 ≤ split ∧ split ≤ capacity) :
    (0 ≤ split ∧ split ≤ capacity - coin) ∨
      (0 ≤ split - coin ∧ split - coin ≤ capacity - coin) := by
  omega

theorem cubicIntensityAtFullSupport (a b c : Int)
    (positive : 0 < a ∧ 0 < b ∧ 0 < c) (degree : a + b + c = 3) :
    a = 1 ∧ b = 1 ∧ c = 1 := by
  omega

theorem halfRowsExcludeIntegralTriple (base x y triple : Int)
    (positive : 0 < x ∧ 0 < y) (paired : x + y = 2 * base)
    (possibilities : triple = 3 * base ∨ triple = 2 * base + x ∨
      triple = 2 * base + y ∨ triple = base + x + y) :
    2 * base < triple ∧ triple < 4 * base := by
  omega

theorem originalFractionalWeight (scaledWeight p q low : Int)
    (parts : scaledWeight = p + q + p - low) (positive : 0 < p ∧ 0 < q)
    (indicator : 0 ≤ low ∧ low ≤ 1) :
    2 ≤ scaledWeight ∧ (low = 0 → 3 ≤ scaledWeight) := by
  omega

theorem lastNegativeEdge (large small signed : Int)
    (counts : 0 ≤ large ∧ large ≤ 3 ∧ 0 ≤ small)
    (relation : small = large + 3 * signed)
    (negative : signed < 0) :
    signed = -1 ∧ large = 3 ∧ small = 0 := by
  omega

end BergeFulkersonRound122
