import Lean

namespace BergeFulkerson.Round230

theorem removeTwoPortVertex (width degree ports next : Nat)
    (hw : width = 4) (hd : degree = 5) (hp : ports = 2)
    (hn : next + 2 * ports = width + degree) : next = 5 := by
  omega

theorem evenIntersectionNoIsolatedHeavyEnd (vertices pairs heavy : Nat)
    (he : vertices % 2 = 0) (hmax : heavy ≤ 1)
    (hcount : vertices = 2 * pairs + heavy) : heavy = 0 := by
  omega

theorem evenIntersectionUsesOnlyTwoUnitEnds (vertices heavy : Nat)
    (he : vertices % 2 = 0) (hmax : heavy ≤ 1)
    (hcount : vertices = 2 + heavy) : vertices = 2 ∧ heavy = 0 := by
  omega

theorem alternatingFourCoordinates (a b c d : Int)
    (h1 : a + b = 0) (h2 : b + c = 0)
    (h3 : c + d = 0) :
    c = a ∧ b = -a ∧ d = -a := by
  omega

theorem quarterPeakAndPartner (high low : Int)
    (hmax : high ≤ 3) (hpeak : 1 < high)
    (hodd : high % 2 = 1) (hpair : high + low = -4) :
    high = 3 ∧ low = -7 := by
  omega

theorem quarterLowCannotUseOutsidePartner (outside pair : Int)
    (hmax : outside ≤ 1) (hmin : -4 ≤ pair)
    (hp : pair = -7 + outside) : False := by
  omega

theorem lightPairSameSum (a b : Int)
    (ha : a = -2 ∨ a = 2) (hb : b = -2 ∨ b = 2)
    (hsum : a + b = -4) : a = -2 ∧ b = -2 := by
  omega

theorem negativeJointUsesTwoDistinctPortSources (awayA nearA count : Nat)
    (ha : 2 ≤ awayA) (hn : 2 ≤ nearA)
    (hbudget : awayA + nearA + count = 4) :
    awayA = 2 ∧ nearA = 2 ∧ count = 0 := by
  omega

theorem missingJointSameHeavyIncidence (left right joint : Nat)
    (hl : 1 + joint + left = 3) (hr : 1 + joint + right = 3) :
    left = right := by
  omega

theorem oneLightTypeAtCollision (a b : Nat)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hdeg : a + b + 2 = 5) :
    (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) := by
  omega

end BergeFulkerson.Round230
