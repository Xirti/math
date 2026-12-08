import Lean

namespace BergeFulkerson.Round241

theorem sevenDegreeRatio (q h : Nat)
    (hq : 1 ≤ q) (hmax : q ≤ 2) (hlt : q < h)
    (havg : 7 * h ≤ 13 * q) : q = 2 ∧ h = 3 := by
  omega

theorem maximumRowCount (units marks : Nat)
    (hu : units ≤ 17) (hcost : 21 + 4 * marks ≤ 3 * units) : marks ≤ 7 := by
  omega

theorem unitBudgetEquality (nodes units ex : Nat)
    (hn : 14 ≤ nodes) (hex : ex + nodes = 24)
    (hbound : 2 * units ≤ nodes + 2 * ex) (hu : 17 ≤ units) :
    nodes = 14 ∧ units = 17 ∧ ex = 10 ∧ 2 * units = nodes + 2 * ex := by
  omega

theorem simpleThreeAndFourCounts (three four : Nat)
    (hn : three + four = 14) (hex : four = 10) : three = 4 := by
  omega

theorem splitUnitGroupUsesAllDeficit (groups rows : Nat)
    (hg : 3 ≤ groups) (hr : 2 ≤ rows)
    (hcost : groups + 2 * (rows - 1) ≤ 5) :
    groups = 3 ∧ rows = 2 ∧ groups + 2 * (rows - 1) = 5 := by
  omega

theorem pureIntegerRows (large unit : Nat)
    (hrows : large + unit = 13) (hweight : 2 * large + unit = 21) :
    large = 8 ∧ unit = 5 := by
  omega

theorem fourHeavyGroupsRequireSixLargeRows (pairs triples rows : Nat)
    (hgroups : pairs + triples = 4) (hrowCount : 2 * pairs + 3 * triples ≤ rows)
    (havailable : rows = 9) : 3 ≤ pairs := by
  omega

theorem fourUnitCenterBudget (units large : Nat) (hcap : units ≤ 17)
    (havg : 7 + 2 * large ≤ units) (hlarge : 5 ≤ large) :
    units = 17 ∧ large = 5 := by
  omega

theorem threeHeavyEdgesNeedSixEnds (edges points : Nat)
    (hmatching : 2 * edges ≤ points) (hcap : points = 4) :
    edges ≤ 2 := by
  omega

end BergeFulkerson.Round241
