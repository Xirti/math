import Lean

namespace BergeFulkersonRound123

theorem twoClosuresFit (left right : Int)
    (minimum : 1 ≤ left ∧ 1 ≤ right)
    (total : left + right ≤ 11) :
    left ≤ 10 ∧ right ≤ 10 := by omega

theorem uncrossedSignedCapacity (s t z w : Int)
    (positive : 0 ≤ s ∧ 0 ≤ t)
    (total : s + t = 6)
    (first : 9 = 3 + 2 * s + 3 * z)
    (second : 9 = 3 + 2 * t + 3 * w)
    (lower : -1 ≤ z ∧ -1 ≤ w) :
    s = 3 ∧ t = 3 ∧ z = 0 ∧ w = 0 := by omega

theorem isolatedSevenCrossingShore (isolated left right union outside n : Int)
    (minima : 7 ≤ isolated ∧ 7 ≤ left ∧ 7 ≤ right ∧ 5 ≤ outside)
    (partition : n = isolated + union + outside)
    (order : n ≤ 22)
    (difference : 6 ≤ 2 * union - left - right) :
    isolated = 7 ∧ left = 7 ∧ right = 7 ∧ union = 10 ∧ outside = 5 ∧ n = 22 := by
  omega

theorem thirdsInOneEdgeFiber (a b c : Int)
    (nonnegative : 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c)
    (sum : a + b + c = 3)
    (congruence : a % 3 = b % 3 ∧ b % 3 = c % 3) :
    (a = 1 ∧ b = 1 ∧ c = 1) ∨
    (a = 3 ∧ b = 0 ∧ c = 0) ∨
    (a = 0 ∧ b = 3 ∧ c = 0) ∨
    (a = 0 ∧ b = 0 ∧ c = 3) := by omega

theorem carrierCountsInDoubleCover (carrier a b c : Int)
    (nonnegative : 0 ≤ carrier ∧ 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c)
    (first : carrier + 3 * a = 4)
    (second : carrier + 3 * b = 4)
    (third : carrier + 3 * c = 4) :
    (carrier = 1 ∧ a = 1 ∧ b = 1 ∧ c = 1) ∨
      (carrier = 4 ∧ a = 0 ∧ b = 0 ∧ c = 0) := by omega

theorem fiveCrossingObstruction (a b x y : Int)
    (lower : 3 ≤ a ∧ 11 ≤ b) (odd : b % 2 = 1 ∧ y % 2 = 1)
    (affine : 3 * y = a + 2 * b ∧ 3 * x = 2 * a + b)
    (bad : y - 5 ≤ 4) :
    a = 5 ∧ b = 11 ∧ x = 7 ∧ y = 9 := by omega

theorem signedSupportFifteenBound (n d b : Int)
    (capacity : n + 2 * d + b ≤ 20 + 2 * d + 2 * b) :
    n ≤ 20 + b := by omega

theorem oneOrTwoNegativeCrossings (k n b marks d defect : Int)
    (range : 1 ≤ k ∧ k ≤ 2 ∧ b ≤ 2 ∧ marks ≤ k)
    (outer : 20 - marks ≤ 10 + d + b)
    (path : 7 - b + marks ≤ defect)
    (oddComponent : 2 * d + defect + 3 ≤ n) (order : n ≤ 22) :
    k = 2 ∧ n = 22 ∧ b = 2 ∧ marks = 2 ∧ d = 6 ∧ defect = 7 := by omega

theorem pairedPathPositions (d b marks : Int)
    (outer : 19 - marks ≤ 10 + d + b) :
    24 - 3 * b ≤ 2 * d + (6 - b + 2 * marks) := by omega

theorem commonOddBlockParityImpossible (d marks defect n : Int)
    (outer : 7 - marks ≤ d) (defectVertices : 5 + marks ≤ defect)
    (marked : marks ≤ 3) (offPath : 2 * d + defect + 12 ≤ n) :
    28 ≤ n := by omega

end BergeFulkersonRound123
