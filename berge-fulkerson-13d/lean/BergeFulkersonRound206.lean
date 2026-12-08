import Lean

namespace BergeFulkerson.Round206

theorem triangleStateWeights (r p q z s a b exterior : Nat)
    (hs : r = p + q + z + s)
    (ha : r = p + z + a) (hb : r = q + z + b)
    (hu : r = p + q + exterior) :
    a = q + s ∧ b = p + s ∧ exterior = z + s := by
  omega

theorem oddCapDegree (r c₁ c₂ c₃ t s₁ s₂ s₃ : Nat)
    (hrows : r = t + s₁ + s₂ + s₃)
    (h₁ : c₁ = t + s₁) (h₂ : c₂ = t + s₂) (h₃ : c₃ = t + s₃) :
    c₁ + s₂ + s₃ = r ∧
      c₁ + s₂ + s₃ = r ∧ c₂ + s₁ + s₃ = r ∧ c₃ + s₁ + s₂ = r := by
  omega

theorem evenCapDegree (r c₁ c₂ c₃ empty p₁₂ p₁₃ p₂₃ : Nat)
    (hrows : r = empty + p₁₂ + p₁₃ + p₂₃)
    (h₁ : c₁ = p₁₂ + p₁₃) (h₂ : c₂ = p₁₂ + p₂₃) (h₃ : c₃ = p₁₃ + p₂₃) :
    c₁ + p₂₃ + empty = r ∧ c₂ + p₁₃ + empty = r ∧
      c₃ + (p₁₂ + empty) = r ∧ p₂₃ + p₁₃ + (p₁₂ + empty) = r := by
  omega

theorem quotientSizeBound (edges components rank loss : Nat)
    (hdegree : 4 * components ≤ 2 * edges + 2)
    (hcycle : edges + 1 = rank + components + loss) :
    components ≤ rank + loss ∧ edges + 1 ≤ 2 * rank + 2 * loss := by
  omega

theorem twoColorPairCounts (ll lr rl rr : Nat)
    (hleft : ll + lr = rl + rr) (hright : ll + rl = lr + rr) :
    ll = rr ∧ lr = rl := by
  omega

theorem degreeFromProtectedLayers (r d pairs distance nullity : Nat)
    (hsize : 2 * distance ≤ pairs)
    (hd : pairs + 2 ≤ d)
    (hpath : nullity ≤ distance)
    (hrank : 2 * r + 1 ≤ d + nullity) :
    4 * r + 4 ≤ 3 * d := by
  omega

theorem degreeBoundLowDegree (r d : Nat) (h : 2 * r ≤ d) (hd : 4 ≤ d) :
    4 * r + 4 ≤ 3 * d := by
  omega

theorem thirteenDimensionDegree (r : Nat) (h : 4 * r + 4 ≤ 3 * 13) : r ≤ 8 := by
  omega

end BergeFulkerson.Round206
