import Lean

namespace BergeFulkerson.Round235

theorem privateCutAtTwoThirds (width crossed : Nat)
    (hlo : 3 ≤ crossed) (hhi : crossed ≤ 11) (hodd : crossed % 2 = 1)
    (htight : 3 * width = 13 + 2 * crossed) : crossed = 7 ∧ width = 9 := by
  omega

theorem oddShoreBudget (u v k d f excess : Nat)
    (hu : 5 ≤ u) (hv : 5 ≤ v) (huo : u % 2 = 1) (hvo : v % 2 = 1)
    (hd : d ≤ 2) (hf : f ≤ 2) (htotal : excess + u + v + k = 24)
    (hbudget : 14 ≤ excess + d + k + f) :
    u = 5 ∨ v = 5 ∨ (u = 7 ∧ v = 7 ∧ d = 2 ∧ f = 2) := by
  omega

theorem fivePointShoreCrossings (a b : Nat)
    (ha : a ≤ 5) (hb : b ≤ 5) (haOdd : a % 2 = 1) (hbOdd : b % 2 = 1)
    (hwidth : a + b = 8) : (a = 5 ∧ b = 3) ∨ (a = 3 ∧ b = 5) := by
  omega

theorem saturatedShoreCrossings (a b c : Nat)
    (hc : 0 < c) (ha : 0 < a + b) (haEven : a % 2 = 0)
    (hleft : a + c = 6) (hwidth : 2 + c + b = 8) :
    (1 + c = 5 ∧ 1 + b = 3) ∨ (1 + c = 3 ∧ 1 + b = 5) := by
  omega

theorem cutRelationReducesModThree (u d₁ d₂ : Int) :
    (3 * u - 2 * d₁ - d₂) % 3 = (d₁ - d₂) % 3 := by
  omega

theorem bridgeShoreNotBipartite (l r internal leftExit rightExit : Nat)
    (hl : 3 * l = internal + leftExit) (hr : 3 * r = internal + rightExit)
    (hbridge : leftExit + rightExit = 1) : False := by
  omega

theorem balancedColorClasses (l r internal leftExit rightExit : Nat)
    (hl : 3 * l = internal + leftExit) (hr : 3 * r = internal + rightExit)
    (hb : leftExit = rightExit) : l = r := by
  omega

theorem equalMatchingExits (l r internal leftExit rightExit : Nat)
    (hl : l = internal + leftExit) (hr : r = internal + rightExit)
    (hb : l = r) : leftExit = rightExit := by
  omega

theorem equalOddCrossingsCannotSumToEight (u v : Nat)
    (hodd : u % 2 = 1) (heq : u = v) (hsum : u + v = 8) : False := by
  omega

end BergeFulkerson.Round235
