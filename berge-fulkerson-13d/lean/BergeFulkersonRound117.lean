import Lean

namespace BergeFulkersonRound117

theorem integralViolationCapacity (p s rows deficit slackP slackX : Int)
    (primeBound : 3 ≤ p) (nonneg : 0 ≤ s)
    (rowsUsed : 1 ≤ rows) (violated : 1 ≤ deficit)
    (pFormula : slackP = s + (p - 1) * rows + p * deficit)
    (xFormula : slackX = (p - 1) * s + rows)
    (matchingBound : slackP ≤ 2 * p - 1) :
    slackP = 2 * p - 1 ∧ slackX = 1 := by
  have hrows : 0 ≤ (p - 1) * (rows - 1) :=
    Int.mul_nonneg (by omega) (by omega)
  have hdeficit : 0 ≤ p * (deficit - 1) :=
    Int.mul_nonneg (by omega) (by omega)
  have hbudget : s + (p - 1) * (rows - 1) + p * (deficit - 1) ≤ 0 := by
    simp only [Int.mul_sub, Int.mul_one]
    omega
  have hs : s = 0 := by omega
  have hrowsZero : (p - 1) * (rows - 1) = 0 := by omega
  have hdeficitZero : p * (deficit - 1) = 0 := by omega
  have hr : rows = 1 := by
    rcases Int.mul_eq_zero.mp hrowsZero with h | h <;> omega
  have hd : deficit = 1 := by
    rcases Int.mul_eq_zero.mp hdeficitZero with h | h <;> omega
  simp [hs, hr, hd] at pFormula xFormula
  omega

theorem sixDegreeObstructionOrder (s rows deficit slackP slackX vertices : Int)
    (rowsUsed : 1 ≤ rows) (violated : 1 ≤ deficit)
    (pFormula : slackP = s + 2*rows + 3*deficit)
    (xFormula : slackX = 2*s + rows)
    (capacity : slackP - slackX ≤ 2)
    (vertexBound : 2*(2*slackP+1) ≤ vertices) : 30 ≤ vertices := by
  omega

theorem largerSelectionOffFace (s a c d e f deficit slackP slackBoth : Int)
    (nonneg : 0 ≤ s ∧ 0 ≤ a ∧ 0 ≤ c ∧ 0 ≤ d ∧ 0 ≤ e ∧ 0 ≤ f)
    (violated : 1 ≤ deficit)
    (pFormula : 3 * slackP = s + 2*a + 4*c + 2*d + 8*e + 6*f + 5*deficit)
    (bothFormula : slackBoth = slackP + c + d - e - f) : 0 < slackBoth := by
  omega

theorem oppositeSelectionTightCut (s a b c d e f deficit slackP slackX : Int)
    (nonneg : 0 ≤ c ∧ 0 ≤ d ∧ 0 ≤ e ∧ 0 ≤ f)
    (violated : 1 ≤ deficit)
    (bFormula : b = c + 3*e + 2*f + deficit)
    (oppositeOnFace : 0 = s - a + 2*b + 2*c + 5*d - 7*e - 4*f)
    (pFormula : 3 * slackP = s + 2*a + 4*c + 2*d + 8*e + 6*f + 5*deficit)
    (xFormula : 3 * slackX = 2*s + a + b + c + d + e + f)
    (capacity : slackP - slackX ≤ 2) :
    b = 1 ∧ (6 + 2*slackX) - (1 + 2*slackP) = 1 := by
  omega

theorem edgeCapacity (a b c d e f x s g p q : Int)
    (bits : 0 ≤ a ∧ a ≤ 1 ∧ 0 ≤ b ∧ b ≤ 1 ∧ 0 ≤ c ∧ c ≤ 1 ∧
      0 ≤ d ∧ d ≤ 1 ∧ 0 ≤ e ∧ e ≤ 1 ∧ 0 ≤ f ∧ f ≤ 1)
    (support : 1 ≤ x) (largeCount : 0 ≤ s)
    (matchings : 0 ≤ p ∧ p ≤ 1 ∧ 0 ≤ q ∧ q ≤ 1)
    (weighted : 3*x = 2*s + a + b + c + d + e + f) (shift : g = s - x)
    (pFormula : p = g + a + 2*b + d - 2*e - f)
    (qFormula : q = g + b + c + 2*d - 2*e - f) : b ≤ q + x - p := by
  have hbUpper := bits.2.2.2.1
  by_cases h : x - p ≥ 1
  · clear bits weighted shift pFormula qFormula
    omega
  obtain ⟨hx, hp⟩ : x = 1 ∧ p = 1 := by
    clear bits weighted shift pFormula qFormula
    omega
  subst hx
  subst hp
  by_cases hb : b = 0
  · clear bits weighted shift pFormula qFormula
    omega
  have hb' : b = 1 := by
    clear weighted shift pFormula qFormula
    omega
  subst hb'
  have hs : s = 0 ∨ s = 1 := by
    clear shift pFormula qFormula
    omega
  rcases hs with hs | hs
  · subst hs
    have hsum : a+c+d+e+f=2 := by omega
    have hbal : a+d=2*e+f := by omega
    have hq : q=c+2*d-2*e-f := by omega
    clear weighted shift pFormula qFormula largeCount
    have he : e=0 := by
      by_cases h : e=0
      · exact h
      have he' : e=1 := by omega
      have had : a=1 ∧ d=1 := by omega
      omega
    subst he
    have hf : f=1 := by
      by_cases h : f=1
      · exact h
      have hf' : f=0 := by omega
      have had : a=0 ∧ d=0 := by omega
      omega
    subst hf
    have hc : c=0 := by omega
    omega
  · subst hs
    have hsum : a+c+d+e+f=0 := by omega
    have hp : 1=a+2+d-2*e-f := by omega
    clear weighted shift pFormula qFormula
    omega

theorem repairThroughOtherGroup (i jPlus jMinus kPlus kMinus : Int) :
    -i + jPlus + 3*kPlus + 2*kMinus =
      (jPlus+jMinus-i) + (kPlus+kMinus-jMinus) + 2*kPlus + kMinus := by
  omega

theorem repairTwoMinusColumns (i j kPlus kMinus : Int) :
    -i - j + 4*kPlus + 3*kMinus =
      (kPlus+kMinus-i) + (kPlus+kMinus-j) + 2*kPlus + kMinus := by
  omega

theorem positiveSingleGroupOffFace (sumLarge sumSmall deficit diff slack : Int)
    (largeNonneg : 0 ≤ sumLarge) (positive : 0 < diff)
    (violated : 1 ≤ deficit) (smallBound : 2*diff+deficit ≤ sumSmall)
    (slackFormula : 3*slack = sumLarge+2*sumSmall+3*deficit) : diff < slack := by
  omega

theorem extremeNegativeSlopeOnPositiveEdge (base iPair kPair difference value : Int)
    (baseBound : 0 ≤ base ∧ base ≤ 1) (iBound : 0 ≤ iPair ∧ iPair ≤ 2)
    (kNonneg : 0 ≤ kPair) (positive : 0 < difference)
    (valueFormula : value = base + iPair - kPair - 3*difference)
    (edgeLower : 0 ≤ value) : difference = 1 ∧ iPair = 2 ∧ kPair = 0 := by
  omega

theorem extremeNegativeSlopeOnNegativeEdge (base iPair kPair difference value : Int)
    (baseNonneg : 0 ≤ base) (iNonneg : 0 ≤ iPair)
    (kBound : 0 ≤ kPair ∧ kPair ≤ 2) (negative : difference < 0)
    (valueFormula : value = base + iPair - kPair - 3*difference)
    (edgeUpper : value ≤ 1) : difference = -1 ∧ iPair = 0 ∧ kPair = 2 := by
  omega

theorem twoUnitsFromDistinctRows (a b c e shift : Int) :
    2*a+b+c+e-2*shift = (a-shift)+(a-shift)+b+c+e := by omega

end BergeFulkersonRound117
