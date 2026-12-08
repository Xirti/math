import Lean

namespace BergeFulkerson.Round205

/-- Three odd-cut types determine the triple row count and all singleton counts. -/
theorem oddStateCounts (rows c₁ c₂ c₃ triple a₁ a₂ a₃ : Nat)
    (hrows : rows = triple + a₁ + a₂ + a₃)
    (h₁ : c₁ = triple + a₁) (h₂ : c₂ = triple + a₂) (h₃ : c₃ = triple + a₃) :
    c₁ + c₂ + c₃ = rows + 2 * triple ∧
      a₁ = c₁ - triple ∧ a₂ = c₂ - triple ∧ a₃ = c₃ - triple := by
  omega

/-- Three even-cut types determine the paired counts and the empty count. -/
theorem evenStateCounts (rows c₁ c₂ c₃ empty p₁₂ p₁₃ p₂₃ : Nat)
    (hrows : rows = empty + p₁₂ + p₁₃ + p₂₃)
    (h₁ : c₁ = p₁₂ + p₁₃) (h₂ : c₂ = p₁₂ + p₂₃) (h₃ : c₃ = p₁₃ + p₂₃) :
    c₁ + c₂ = 2 * p₁₂ + c₃ ∧
      c₁ + c₃ = 2 * p₁₃ + c₂ ∧
      c₂ + c₃ = 2 * p₂₃ + c₁ ∧
      2 * rows = 2 * empty + c₁ + c₂ + c₃ := by
  omega

/-- The two marked components may have degree two. Every other one has degree at least four. -/
theorem rankOneQuotient (q components : Nat)
    (hcomponents : 2 ≤ components)
    (hdegree : 4 * components ≤ 2 * q + 4)
    (hcycle : q ≤ components + 1)
    (hparity : q % 2 = 0) :
    (q = 2 ∧ components = 2) ∨ (q = 4 ∧ components = 3) := by
  omega

theorem quotientSizeBound (q components rank parityLoss : Nat)
    (hdegree : 4 * components ≤ 2 * q + 4)
    (hcycle : q + 1 = rank + components + parityLoss) :
    components ≤ rank + 1 + parityLoss ∧ q ≤ 2 * rank + 2 * parityLoss := by
  omega

theorem nineDegreeShortening (size rank dimension redundancy : Nat)
    (hsize : size ≤ 6)
    (hrank : 1 ≤ rank)
    (hdimension : 6 + rank ≤ dimension + size)
    (hredundancy : redundancy + rank ≤ 10) :
    (2 ≤ rank → 2 ≤ dimension ∧ redundancy ≤ 8) ∧
      (size ≤ 4 → 3 ≤ dimension ∧ redundancy ≤ 9) := by
  omega

theorem triangularShoreWeights (r w inside triple : Nat)
    (hind : r = 1 + w + inside) (hstrict : r + 2 ≤ r - 2 + w + w)
    (hr : 3 ≤ r) (htriple : r - 2 + w + w = r + 2 * triple)
    (hrows : 2 * w ≤ 6) :
    (w = 2 ∨ w = 3) ∧ inside + 1 + w = r ∧ triple = w - 1 := by
  omega

end BergeFulkerson.Round205
