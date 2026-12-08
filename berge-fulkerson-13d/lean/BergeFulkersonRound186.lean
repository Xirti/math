import Lean

namespace BergeFulkersonRound186

theorem fourRegularPrivateWidths (h width crossing : Nat)
    (pos : 1 ≤ h) (widthEq : width = 4 + h)
    (even : width % 2 = 0)
    (crossEq : crossing = 2 * h + 1) (capacity : crossing ≤ width) :
    width = 6 ∧ crossing = 5 := by
  omega

theorem privateZeroBudget (crossing inSupport zeroEdges light heavy : Nat)
    (five : crossing = 5)
    (split : crossing = inSupport + zeroEdges)
    (supportBound : inSupport ≤ 3)
    (zeroSplit : zeroEdges = light + heavy)
    (capacityBound : crossing + heavy ≤ 6) :
    2 ≤ zeroEdges ∧ 1 ≤ light := by
  omega

theorem twoHeavyTypesCannotShareAPrivateCut (used heavy : Nat)
    (five : used = 5) (cutBudget : used + heavy ≤ 6) :
    heavy ≤ 1 := by
  omega

theorem privateOverlapContradiction (otherCrossing : Nat)
    (single : otherCrossing = 1) (twoShared : 2 ≤ otherCrossing) :
    False := by
  omega

theorem splitFourLabels (left right : Nat)
    (four : left + right = 4) (leftBound : left ≤ 2) (rightBound : right ≤ 2) :
    left = 2 ∧ right = 2 := by
  omega

theorem connectedLabelBudget (labels triangles : Nat)
    (dimension : labels + triangles = 5)
    (minDegree : 10 ≤ 2 * labels) :
    labels = 5 ∧ triangles = 0 := by
  omega

theorem externalCycleLabelBudget (crossing labels triangles : Nat)
    (dimension : labels + triangles = 6) (minCut : 6 ≤ crossing)
    (available : crossing ≤ labels) :
    crossing = 6 ∧ labels = 6 ∧ triangles = 0 := by
  omega

theorem stretchBudgetWithExternalCycle (stretches exterior order : Nat)
    (count : order = 10 + 2 * stretches + exterior)
    (exteriorSize : 6 ≤ exterior) (orderBound : order ≤ 20) :
    stretches ≤ 2 := by
  omega

theorem degreeTwoRowCannotUseTwoSupportedTypes (supported extra crossing : Nat)
    (twoSupport : supported ≤ 2) (twoExtra : extra ≤ 2)
    (crossingBound : crossing ≤ supported + extra) : crossing < 5 := by
  omega

theorem twoStretchedBranchesConsumeAllStretchBudget (first second other : Nat)
    (usesFirst : 1 ≤ first) (usesSecond : 1 ≤ second)
    (budget : first + second + other ≤ 2) :
    first = 1 ∧ second = 1 ∧ other = 0 := by
  omega

theorem fourRowsCannotHaveDistinctTwoSidedCuts (a b c d : Bool) :
    a = b ∨ a = c ∨ a = d ∨ b = c ∨ b = d ∨ c = d := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

end BergeFulkersonRound186
