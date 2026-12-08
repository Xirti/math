import Lean

namespace BergeFulkerson.Round199

/-- The odd shore contributes an internal cut of size c and sees b of four
    ports. The even shore and the seam contribute d and t, respectively. -/
theorem badFourPortIff (s c b d t : Nat)
    (hb : b ≤ 4)
    (hleft : s ≤ c + b)
    (hright : s ≤ c + (4 - b))
    (hparity : (c + d + t) % 2 = s % 2) :
    c + d + t < s ↔ b = 2 ∧ c + 2 = s ∧ d = 0 ∧ t = 0 := by
  omega

/-- For two ports, the corresponding four-port obstruction cannot occur. -/
theorem twoPortSafe (s c b d t : Nat)
    (hb : b ≤ 2)
    (hleft : s ≤ c + b)
    (hright : s ≤ c + (2 - b))
    (hparity : (c + d + t) % 2 = s % 2) :
    s ≤ c + d + t := by
  omega

/-- The two odd one-port regions after uncrossing would exceed the sum of
    two deficient internal cuts. -/
theorem oddOnePortRegionsContradict (s x y p q : Nat)
    (hx : x + 2 = s) (hy : y + 2 = s)
    (hp : s ≤ p + 1) (hq : s ≤ q + 1)
    (huncross : p + q ≤ x + y) : False := by
  omega

end BergeFulkerson.Round199
