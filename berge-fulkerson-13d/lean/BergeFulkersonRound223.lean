import Lean

namespace BergeFulkerson.Round223

theorem dangerWithThreeLights (width residual chosen light : Nat)
    (hwidth : 8 ≤ width) (hresidual : residual ≤ 3)
    (hselected : width = residual + chosen) (hodd : chosen % 2 = 1)
    (hlight : light ≤ 3) (hremain : chosen ≤ residual + light) :
    width = 8 ∧ residual = 3 ∧ chosen = 5 := by
  omega

theorem lowCostCount (cheap excessX excessC load loss : Nat)
    (hcount : cheap ≤ 2)
    (hbudget : 2 * cheap = 2 + 2 * excessX + excessC + load + loss) :
    (cheap = 1 ∧ excessX = 0 ∧ excessC = 0 ∧ load = 0 ∧ loss = 0) ∨
      (cheap = 2 ∧ excessX ≤ 1) := by
  omega

theorem fiveRegularNonPetersenContribution
    (degree order excess grouped labels tagged : Nat)
    (hdegree : 3 ≤ degree ∧ degree ≤ 5) (horder : 12 ≤ order)
    (hexcess : degree ≤ excess + 3)
    (hdim : 2 * grouped = order + excess + 2)
    (htags : grouped + labels ≤ tagged + degree) :
    labels + 3 ≤ tagged ∧ (tagged = labels + 3 → degree = 5) := by
  omega

theorem twoBadTerminalBudget (root other rest : Nat)
    (hroot : 7 ≤ root) (hother : 3 ≤ other) (htotal : root + other + rest ≤ 10) :
    root = 7 ∧ other = 3 ∧ rest = 0 := by
  omega

theorem threeExclusiveCutsInsideBudget (types components : Nat)
    (hwidth : 12 ≤ types) (hdegree : 2 * components ≤ types) :
    7 + components ≤ types + 1 := by
  omega

theorem twoExclusiveCutsInsideBudget (types components : Nat)
    (hwidth : 8 ≤ types) (hdegree : 2 * components ≤ types) :
    5 + components ≤ types + 1 := by
  omega

theorem sixRegularTwoBadOrders (first second other order : Nat)
    (hfirst : 10 ≤ first) (hsecond : 10 ≤ second) (horder : order ≤ 18)
    (hbudget : first + second + other = order + 2) :
    first = 10 ∧ second = 10 ∧ other = 0 ∧ order = 18 := by
  omega

theorem safeLabelsOverlapFive (left right overlap : Nat)
    (hleft : 3 ≤ left) (hright : 3 ≤ right)
    (hunion : left + right ≤ 5 + overlap) : 1 ≤ overlap := by
  omega

theorem safeLabelsOverlapSix (left right overlap : Nat)
    (hleft : 4 ≤ left) (hright : 4 ≤ right)
    (hunion : left + right ≤ 6 + overlap) : 2 ≤ overlap := by
  omega

end BergeFulkerson.Round223
