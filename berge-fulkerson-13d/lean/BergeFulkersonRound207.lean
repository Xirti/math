import Lean

namespace BergeFulkerson.Round207

theorem starOverflow (rows size length : Nat)
    (hlength : 3 ≤ length)
    (h : rows ≤ size + 2 * (length - 3)) :
    rows < size + 2 * (length - 2) := by
  omega

theorem triangleEquality (rows size length unionSize : Nat)
    (hsize : size ≤ unionSize)
    (hupper : unionSize + 2 * (length - 3) ≤ rows)
    (hlower : rows ≤ size + 2 * (length - 3)) :
    unionSize = size := by
  omega

theorem heavyGeodesicOverflow (r weight length : Nat)
    (hr : 1 ≤ r) (hlength : 1 ≤ length)
    (hweight : r ≤ 2 * weight) (hsteps : r < 2 * length) :
    r - 1 < weight + (length - 1) := by
  omega

theorem twoHeavyDetour (r nullity : Nat)
    (hr : 2 ≤ r) (hnullity : r + 2 ≤ 2 * nullity) :
    2 * r - 2 < 2 * r ∧ 2 * r - 2 ≤ r + 2 * (nullity + 1 - 3) := by
  omega

theorem nextSeamOfSizeFour (following horizontal : Nat)
    (hminimum : 3 ≤ following) (hdegree : 4 + following + 2 * horizontal = 8) :
    following = 4 ∧ horizontal = 0 := by
  omega

theorem eightDegreeRankFiveCases (pairs excess : Nat)
    (hmin : 10 ≤ pairs) (hmax : pairs ≤ 11) (hsize : excess + 2 * pairs = 22) :
    (pairs = 10 ∧ excess = 2) ∨ (pairs = 11 ∧ excess = 0) := by
  omega

theorem shortestPoolWithNoDisjoint (length rank : Nat)
    (hsize : length ≤ 6) (hrank : 2 ≤ rank) (hrestrict : 4 + rank ≤ length) :
    length = 6 ∧ rank = 2 := by
  omega

end BergeFulkerson.Round207
