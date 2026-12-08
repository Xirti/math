import Lean

namespace BergeFulkerson.Round222

theorem positivePivot (p n a coefficient : Int)
    (hsign : 0 < a ∧ a ≤ n ∧ n ≤ p)
    (hrange : -n ≤ coefficient ∧ coefficient ≤ p) :
    0 ≤ p + coefficient ∧ p + coefficient ≤ 2 * p ∧
      0 < p + a ∧ p - a < 2 * p := by
  omega

theorem negativePivot (p n a coefficient : Int)
    (hsign : 0 < a ∧ a ≤ p ∧ p < n)
    (hrange : -n ≤ coefficient ∧ coefficient ≤ p) :
    0 < n - coefficient ∧ n - coefficient ≤ 2 * n ∧
      0 < n - a ∧ n + a < 2 * n := by
  omega

theorem quotientRank (types blocks factors dimension : Nat)
    (hwidth : 4 * factors ≤ types)
    (hdegrees : 2 * blocks ≤ types)
    (hdim : types + 4 ≤ dimension + blocks) : 2 * factors + 4 ≤ dimension := by
  omega

theorem cubicThreeWings (order sep oddBlocks cheap : Nat)
    (hsep : 1 ≤ sep) (horder : order ≤ 22)
    (hodd : sep + 2 ≤ oddBlocks) (hcapacity : 3 * oddBlocks ≤ 3 * sep + 2 * cheap)
    (hsizes : sep + 7 * cheap ≤ order) : sep = 1 ∧ cheap = 3 ∧ order = 22 := by
  omega

theorem heavyDeficiencyAtMostTwo (order sep oddBlocks cheap excess : Nat)
    (horder : 14 ≤ order) (hexcess : order + excess ≤ 22)
    (hcapacity : 3 * oddBlocks ≤ 3 * sep + excess + 2 * cheap)
    (hsizes : sep + oddBlocks + 6 * cheap ≤ order) : oddBlocks < sep + 4 := by
  omega

theorem excessTwoEquality (sep oddBlocks cheap excessX excessR : Nat)
    (hodd : sep + 2 ≤ oddBlocks) (hcheap : cheap ≤ 2)
    (hcapacity : 3 * oddBlocks + 2 * excessX + excessR ≤ 3 * sep + 2 + 2 * cheap) :
    oddBlocks = sep + 2 ∧ cheap = 2 ∧ excessX = 0 ∧ excessR = 0 := by
  omega

theorem atMostTwoLightDanger (width residual chosen light : Nat)
    (hwidth : 8 ≤ width) (hresidual : residual ≤ 3)
    (hselected : width = residual + chosen)
    (hlight : light ≤ 2) (hremain : chosen ≤ residual + light) :
    width = 8 ∧ residual = 3 ∧ chosen = 5 ∧ light = 2 := by
  omega

end BergeFulkerson.Round222
