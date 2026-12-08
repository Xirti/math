import Lean

namespace BergeFulkerson.Round214

theorem boundaryOfTreeTerminal (vertices excess : Nat)
    (hbudget : vertices + excess = 3) (heven : vertices % 2 = 0)
    (hnonempty : vertices ≥ 1) : vertices = 2 := by
  omega

theorem capsHaveAtMostOneExceptionalBlock (first second total : Nat)
    (hfirst : 5 ≤ first) (hsecond : 5 ≤ second)
    (hdisjoint : first + second ≤ total) : 8 < total := by
  omega

theorem witnessQuotientHasTwoBlocks (blocks rank outsideRank : Nat)
    (hblocks : 2 ≤ blocks ∧ blocks ≤ rank)
    (hbudget : rank + outsideRank ≤ 10) (hbig : 6 ≤ outsideRank)
    (hthree : blocks = 3 → rank ≥ 4)
    (hlarge : blocks ≥ 3 → rank = 4 → outsideRank ≥ 7) :
    blocks = 2 := by
  by_cases h : blocks = 2
  · exact h
  · have hr : rank = 4 := by
      by_cases hthird : blocks = 3
      · have := hthree hthird
        omega
      · omega
    have := hlarge (by omega) hr
    omega

theorem oppositeEvenBlockSize (width rank vertices excess : Nat)
    (hwidth : 3 ≤ width ∧ width ≤ 5) (hrank : rank + width ≤ 5)
    (hsize : vertices + excess = width + 2 * rank) (heven : vertices % 2 = 0) :
    vertices ≤ 6 ∧ (width = 5 → vertices ≤ 4) := by
  omega

theorem fourColorQuotientContradiction (blocks edges rank : Nat)
    (hblocks : blocks ≤ rank) (hrank : rank ≤ 10)
    (hconnected : edges + 1 = blocks + rank) (hcuts : 24 ≤ edges) : False := by
  omega

theorem evenSixVertexThetaLengths (a b c : Nat)
    (hpositive : 1 ≤ a ∧ 1 ≤ b ∧ 1 ≤ c)
    (hodd : a % 2 = 1 ∧ b % 2 = 1 ∧ c % 2 = 1)
    (hsimple : 3 ≤ b ∧ 3 ≤ c) (hsize : a + b + c ≤ 7) :
    a = 1 ∧ b = 3 ∧ c = 3 := by
  omega

theorem atMostTwoSupportComponents (omissions components : Nat)
    (hloss : omissions ≤ components)
    (hdegree : 4 * components ≤ 2 * omissions + 4) : components ≤ 2 := by
  omega

end BergeFulkerson.Round214
