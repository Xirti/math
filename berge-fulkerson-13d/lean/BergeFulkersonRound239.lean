import Lean

namespace BergeFulkerson.Round239

theorem twoUnitTypesSafe (w s : Nat) (hw : 7 ≤ w)
    (hOddW : w % 2 = 1) (hOddS : s % 2 = 1)
    (hcount : 2 * s ≤ w + 2) : s + 4 ≤ w := by
  omega

theorem extremeCutAtTwoThirds (width crossed : Nat)
    (hwidth : width % 2 = 1) (hcrossed : crossed % 2 = 1)
    (hmin : 3 ≤ crossed) (hmax : crossed ≤ 12)
    (heq : 3 * width = 13 + 2 * crossed) : width = 9 ∧ crossed = 7 := by
  omega

theorem unitTypeBudget (nodes units left right centerUnits : Nat)
    (hunit : 2 * units + nodes = 48)
    (havg : 45 + 2 * (centerUnits - 3) ≤ 3 * units)
    (hc : 5 ≤ centerUnits) (hl : 7 ≤ left) (hr : 7 ≤ right)
    (hsplit : nodes = left + right) :
    nodes = 14 ∧ left = 7 ∧ right = 7 ∧ units = 17 ∧ centerUnits ≤ 6 := by
  omega

theorem admissiblePortPairTriangle (ports internal f takeU takeV : Nat)
    (hbound : ports + internal ≤ 6)
    (hcritical : ports + internal = 6 → takeU = 1 ∧ takeV = 1) :
    2 * (ports + internal) ≤ 8 + 2 + takeU + takeV + f := by
  omega

theorem projectedTriangleCut (inside cut : Nat)
    (hc : cut + 2 * inside = 24) (hi : inside ≤ 8) : 8 ≤ cut := by
  omega

theorem remainingCutIsTight (original center crossing rem : Nat)
    (ho : original = 9) (hm : center = 7) (hx : crossing = 3)
    (hrem : rem + center + crossing = 2 * original) : rem = 8 := by
  omega

theorem unitLowerBound (r w s u : Nat) (hwidth : r + 2 ≤ w)
    (hfailure : w + 3 ≤ s + r) (hcost : 2 * s ≤ w + u) :
    8 ≤ r + u := by
  omega

theorem sixDegreeExtremalCut (w s : Nat) (hs : 3 ≤ s) (hsmax : s ≤ 6)
    (hsodd : s % 2 = 1) (hw : 8 ≤ w) (hweven : w % 2 = 0)
    (hlessThanOne : w < s + 5) : w = 8 ∧ s = 5 := by
  omega

end BergeFulkerson.Round239
