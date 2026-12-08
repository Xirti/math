import Lean

namespace BergeFulkersonRound88

theorem twofoldComplementDegree (s r d : Nat)
    (degree : d + 2 * r = s) (lastRank : s ≤ 2 * r + 3) :
    d ≤ 3 := by
  omega

theorem positiveSmallPool (columns groups : Nat)
    (twoPerGroup : 2 * groups ≤ columns) (small : columns ≤ 5) :
    groups ≤ 2 := by
  omega

theorem halfCutPoolBounds (selected supported nullEdges a b : Nat)
    (matchingCut : selected = supported + nullEdges)
    (crossing : selected = 5) (capacity : supported ≤ 3)
    (distinctWitnesses : nullEdges + 1 ≤ a)
    (threeValent : 6 ≤ b) (slots : a + b = 11) :
    3 ≤ a ∧ a ≤ 5 ∧ 6 ≤ b ∧ b ≤ 8 := by
  omega

theorem tenColumnThirdGroup (a k c : Nat)
    (count : a + k + c = 10) (high : 1 ≤ a)
    (cut : 6 ≤ k ∨ (3 ≤ a ∧ 5 ≤ k)) :
    c ≤ 3 := by
  omega

theorem elevenColumnThirdGroup (a k c : Nat)
    (count : a + k + c = 11) (high : 1 ≤ a)
    (third : 4 ≤ c) (cut : 4 ≤ k) (minimum : k = 4 → 3 ≤ a) :
    (a = 3 ∧ k = 4 ∧ c = 4) ∨
    (a = 2 ∧ k = 5 ∧ c = 4) ∨
    (a = 1 ∧ k = 5 ∧ c = 5) ∨
    (a = 1 ∧ k = 6 ∧ c = 4) := by
  omega

theorem binaryPhaseMajority (first second d copies : Nat)
    (total : first + second = d)
    (budget : d ≤ 2 * copies)
    (threshold : 2 * copies ≤ d + 1) :
    copies ≤ first ∨ copies ≤ second := by
  omega

theorem pureColumnTypes (s a k : Nat)
    (total : a + k = s) (degree : 2 * a + k = 12) :
    (s = 10 → a = 2 ∧ k = 8) ∧ (s = 11 → a = 1 ∧ k = 10) := by
  omega

end BergeFulkersonRound88
