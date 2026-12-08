import Lean

namespace BergeFulkersonRound182

theorem edgeSynchronizesParity (a b edge : Int)
    (load : a + b = 2 * edge) :
    a % 2 = b % 2 := by
  omega

theorem oddPairFillsUnitEdge (a b edge : Int)
    (binary : edge = 0 ∨ edge = 1)
    (aNonneg : 0 ≤ a) (bNonneg : 0 ≤ b)
    (aOdd : a % 2 = 1) (bOdd : b % 2 = 1)
    (load : a + b = 2 * edge) :
    a = 1 ∧ b = 1 ∧ edge = 1 := by
  omega

theorem signedSumOddRequiresOdd (terms : List (Int × Int))
    (odd : (terms.map fun p => p.1 * p.2).sum % 2 = 1) :
    ∃ term ∈ terms, term.2 % 2 = 1 := by
  induction terms with
  | nil => simp at odd
  | cons term tail ih =>
    by_cases oddTerm : term.2 % 2 = 1
    · exact ⟨term, List.mem_cons_self, oddTerm⟩
    · have evenValue : term.2 = 2 * (term.2 / 2) := by omega
      have evenProduct : term.1 * term.2 = 2 * (term.1 * (term.2 / 2)) := by
        calc
          term.1 * term.2 = term.1 * (2 * (term.2 / 2)) :=
            congrArg (term.1 * ·) evenValue
          _ = _ := by rw [← Int.mul_assoc, Int.mul_comm term.1 2, Int.mul_assoc]
      simp only [List.map_cons, List.sum_cons, evenProduct] at odd
      have oddTail : (tail.map fun p => p.1 * p.2).sum % 2 = 1 := by omega
      obtain ⟨witness, memTail, witnessOdd⟩ := ih oddTail
      exact ⟨witness, List.mem_cons_of_mem _ memTail, witnessOdd⟩

theorem vertexLoadBound (uses doubledDegree : Nat)
    (degreeBound : doubledDegree ≤ 2) (load : uses ≤ doubledDegree) :
    uses ≤ 2 := by
  omega

theorem petersenNegativeCoordinate (a b c d e f : Int)
    (degree : a + b + c + d + e + f = 6) (negative : a < 0)
    (ab : 0 ≤ a + b) (ac : 0 ≤ a + c) (ad : 0 ≤ a + d)
    (ae : 0 ≤ a + e) (af : 0 ≤ a + f) :
    a = -1 := by
  omega

theorem petersenExceptionalProfile (b c d e f : Int)
    (degree : b + c + d + e + f = 7)
    (hb : 1 ≤ b ∧ b % 2 = 1) (hc : 1 ≤ c ∧ c % 2 = 1)
    (hd : 1 ≤ d ∧ d % 2 = 1) (he : 1 ≤ e ∧ e % 2 = 1)
    (hf : 1 ≤ f ∧ f % 2 = 1) :
    (b = 3 ∧ c = 1 ∧ d = 1 ∧ e = 1 ∧ f = 1) ∨
    (b = 1 ∧ c = 3 ∧ d = 1 ∧ e = 1 ∧ f = 1) ∨
    (b = 1 ∧ c = 1 ∧ d = 3 ∧ e = 1 ∧ f = 1) ∨
    (b = 1 ∧ c = 1 ∧ d = 1 ∧ e = 3 ∧ f = 1) ∨
    (b = 1 ∧ c = 1 ∧ d = 1 ∧ e = 1 ∧ f = 3) := by
  omega

theorem oppositeDefectsCancel (a b : Int)
    (aOdd : a % 2 = 1) (bOdd : b % 2 = 1)
    (aBound : -1 ≤ a) (bBound : -1 ≤ b)
    (distinctDefects : 1 ≤ a ∨ 1 ≤ b) :
    0 ≤ a + b ∧ (a + b) % 2 = 0 := by
  omega

theorem twoAvoidedEdgesRuleOutBadStar (zUsed zAvoided : Nat)
    (starSize : zUsed + zAvoided = 5) (avoidance : 2 ≤ zAvoided) :
    zUsed < 4 := by
  omega

theorem fourPortsConstrainExchangeCycle
    (common onCycle offCycle : Nat)
    (ports : common + onCycle + offCycle = 4)
    (noAvoidance : offCycle ≤ 1) :
    3 ≤ common + onCycle := by
  omega

theorem oppositeSignsForceZero (a b t : Int)
    (positive : 0 < a) (negative : b < 0)
    (first : a * t ≤ 0) (second : b * t ≤ 0) :
    t = 0 := by
  rcases Int.lt_trichotomy t 0 with ht | ht | ht
  · have conflict := Int.mul_pos_of_neg_of_neg negative ht
    omega
  · exact ht
  · have conflict := Int.mul_pos positive ht
    omega

end BergeFulkersonRound182
