import Lean

namespace BergeFulkerson.Round200

/-- Edge and vertex counts turn the private-cut and port budgets into the
    dimension bound. Equality exhausts both budgets. -/
theorem dimensionAndEquality (r d m n excess pathExtra leftover : Nat)
    (hr : 4 ≤ r)
    (hdim : m + 4 = d + n)
    (hexcess : excess + n + 4 = 2 * d)
    (hprivate : 8 * (r - 2) + n + 2 * pathExtra + 2 * leftover ≤ 2 * m)
    (hports : 4 ≤ excess + 2 * pathExtra + 2 * leftover) :
    2 * r ≤ d ∧
      (d = 2 * r →
        excess + 2 * pathExtra + 2 * leftover = 4 ∧
          8 * (r - 2) + n + 2 * pathExtra + 2 * leftover = 2 * m) := by
  constructor
  · omega
  · intro hd
    exact ⟨by omega, by omega⟩

/-- A size-one residual cut cannot come from an original odd cut if the
    peeled perfect matching contributes at most one crossing. -/
theorem bridgeContradiction (r crossings : Nat)
    (hr : 4 ≤ r) (hc : crossings ≤ 1)
    (hcut : r ≤ 1 + (r - 3) * crossings) : False := by
  have hc' : crossings = 0 ∨ crossings = 1 := by omega
  rcases hc' with h | h <;> simp [h] at hcut <;> omega

end BergeFulkerson.Round200
