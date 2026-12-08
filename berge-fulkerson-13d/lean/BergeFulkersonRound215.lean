import Lean

namespace BergeFulkerson.Round215

theorem smallUnicyclicEnd (vertices excess : Nat)
    (hbudget : vertices + excess = 5)
    (hsize : vertices ≥ 3) (heven : vertices % 2 = 0) :
    vertices = 4 ∧ excess = 1 := by
  omega

theorem evenJointBlocksHaveNoExtraProjection (blocks epsilon delta : Nat)
    (hblocks : 3 ≤ blocks) (hepsilon : epsilon ≤ 1) (hdelta : delta ≤ 1)
    (hbudget : blocks + epsilon = 3 + delta)
    (heven : epsilon = 0 → delta = 0) :
    blocks = 3 := by
  omega

theorem middleBudgetWithWidthThree
    (otherWidth leftRank middleRank rightRank middleVertices : Nat)
    (hl : 2 ≤ leftRank) (hr3 : otherWidth = 3 → 2 ≤ rightRank)
    (hrank : leftRank + middleRank + rightRank + 3 + otherWidth = 12)
    (hbudget : middleVertices + 2 ≤ 3 + otherWidth + 2 * middleRank)
    (heven : middleVertices % 2 = 0) :
    (otherWidth = 3 → middleVertices ≤ 8) ∧
    (otherWidth = 4 → middleVertices ≤ 10 ∧ (middleVertices = 10 → middleRank = 3)) ∧
    (otherWidth = 5 → middleRank ≤ 2) := by
  constructor
  · intro h
    have := hr3 h
    omega
  constructor
  · intro h
    omega
  · intro h
    omega

theorem rankSplits (a b : Nat)
    (ha : a ≥ 2) (hab : a ≤ b) (hsum : a + b = 8) :
    (a = 2 ∧ b = 6) ∨ (a = 3 ∧ b = 5) ∨ (a = 4 ∧ b = 4) := by
  omega

theorem sameTerminalLargerSmallEnd (width : Nat)
    (hwidth : width ≥ 3) (hbudget : 7 + width ≤ 10) : width = 3 := by
  omega

theorem twoWidthFourWitnesses (widthThree widthFour widthFive : Nat)
    (hsum : widthThree + widthFour + widthFive = 6)
    (hthree : widthThree ≤ 3) (hfive : widthFive ≤ 1) :
    widthFour ≥ 2 := by
  omega

end BergeFulkerson.Round215
