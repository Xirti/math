import Lean

namespace BergeFulkerson.Round224

theorem adjacentSupportExchange (target left right common union dimension : Nat)
    (hleft : left = target) (hright : right = target)
    (hunion : union + common = left + right)
    (hrank : union ≤ dimension + 1) (hbudget : dimension ≤ target + 1)
    (hchange : common + 2 ≤ left) :
    left = common + 2 ∧ right = common + 2 := by
  omega

theorem fourExclusiveCuts (types components : Nat)
    (hwidth : 16 ≤ types) (heven : types % 2 = 0)
    (hdegree : 2 * components ≤ types) (hrank : types + 1 ≤ 10 + components) :
    (types = 16 ∧ (components = 7 ∨ components = 8)) ∨
      (types = 18 ∧ components = 9) := by
  omega

theorem twoExclusiveCuts (types components : Nat)
    (hwidth : 8 ≤ types) (hdegree : 2 * components ≤ types)
    (hrank : types + 1 ≤ 5 + components) :
    types = 8 ∧ components = 4 := by
  omega

theorem twoOddCyclesWithEvenExterior (excess exterior : Nat)
    (hsize : exterior + excess ≤ 10) (hpath : excess + 2 ≤ exterior)
    (heven : excess % 2 = 0) :
    excess = 0 ∨ excess = 2 ∨ excess = 4 := by
  omega

theorem noBridgeInLargeShore (ports : Nat)
    (hfirst : 4 ≤ 1 + ports) (hsecond : 4 + ports ≤ 5) : False := by
  omega

theorem oneMarkedOddShore (oldWidth ports markerWidth : Nat)
    (hwidth : oldWidth + markerWidth = 5)
    (hfirst : 7 ≤ oldWidth + ports) (hsecond : 7 + ports ≤ oldWidth + 4) :
    oldWidth = 5 ∧ ports = 2 ∧ markerWidth = 0 := by
  omega

theorem crossingOddShores (oddOne oddTwo evenOne evenTwo diagonalOdd diagonalEven
    first firstOpp second secondOpp : Nat)
    (hoddOne : oddOne = 4) (hoddTwo : 4 ≤ oddTwo)
    (hevenOne : 5 ≤ evenOne) (hevenTwo : 5 ≤ evenTwo)
    (ho1 : oddOne = first + firstOpp + diagonalOdd)
    (ho2 : oddTwo = second + secondOpp + diagonalOdd)
    (he1 : evenOne = first + second + diagonalEven)
    (he2 : evenTwo = firstOpp + secondOpp + diagonalEven)
    (hq : firstOpp + second + diagonalOdd + diagonalEven = 5)
    (ht : first + secondOpp + diagonalOdd + diagonalEven = 5) :
    diagonalOdd = 0 ∧ evenOne = 5 ∧ evenTwo = 5 ∧ first = 2 ∧ firstOpp = 2 ∧
      ((oddTwo = 4 ∧ diagonalEven = 1 ∧ second = 2 ∧ secondOpp = 2) ∨
        (oddTwo = 6 ∧ diagonalEven = 0 ∧ second = 3 ∧ secondOpp = 3)) := by
  omega

theorem twoTypeClosureBudget (left right : Nat)
    (hleft : 1 ≤ left) (hright : 1 ≤ right) (hsum : left + right ≤ 11) :
    left + 1 ≤ 11 ∧ right + 1 ≤ 11 ∧ (left + 1 ≤ 6 ∨ right + 1 ≤ 6) := by
  omega

theorem twoThirdsSupportEleven (large small : Nat)
    (hcount : large + small = 11) (hweight : 2 * large + small = 15) :
    large = 4 ∧ small = 7 := by
  omega

theorem twoThirdsSupportTwelve (large small : Nat)
    (hcount : large + small = 12) (hweight : 2 * large + small = 15) :
    large = 3 ∧ small = 9 := by
  omega

theorem fiveDegreeDoubleTypeBudget (degreeFour degreeFive splitCubic units doubled : Nat)
    (hunit : 2 * units + degreeFour + degreeFive + splitCubic = 44)
    (hdoubled : 2 * doubled = degreeFour + 2 * splitCubic)
    (hmany : 20 ≤ units) :
    doubled ≤ 4 ∧ (doubled = 4 → degreeFour = 0 ∧ degreeFive = 0 ∧ splitCubic = 4) := by
  omega

end BergeFulkerson.Round224
