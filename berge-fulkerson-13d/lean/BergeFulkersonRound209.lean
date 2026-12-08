import Lean

namespace BergeFulkerson.Round209

theorem shortPoolIntersection (common : Nat)
    (hsections : 2 * common ≤ 12)
    (hdistance : 6 ≤ 12 - 2 * common) :
    common ≤ 3 := by
  omega

theorem sharedTypeIsUnit (weight uses : Nat)
    (hweight : 1 ≤ weight) (hcount : 2 * weight = uses) (hbound : uses ≤ 3) :
    weight = 1 := by
  omega

theorem middleBlockBudget (left right a b c : Nat)
    (hleft : 4 ≤ left) (hright : 4 ≤ right)
    (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c)
    (hbudget : left + right + a + b + c ≤ 20) :
    left ≤ 10 ∧ right ≤ 10 ∧ a ≤ 8 ∧ b ≤ 8 ∧ c ≤ 8 := by
  omega

theorem endBlockOfOrderTen (right a b c : Nat)
    (hright : 4 ≤ right)
    (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c)
    (hbudget : 10 + right + a + b + c ≤ 20) :
    right = 4 ∧ a = 2 ∧ b = 2 ∧ c = 2 := by
  omega

theorem evenWidthBound (width : Nat) (hwidth : width ≤ 3) (heven : width % 2 = 0) :
    width ≤ 2 := by
  omega

theorem tenVertexEndTypeBudget (types : Nat) (hdegrees : 2 * types + 5 = 31) :
    types + 1 < 15 := by
  omega

theorem cubicRankThreeOnlyFour (types components : Nat)
    (heven : types % 2 = 0)
    (hcomponents : 2 ≤ components ∧ components ≤ 3)
    (hrank : types = components + 2) :
    types = 4 ∧ components = 2 := by
  omega

end BergeFulkerson.Round209
