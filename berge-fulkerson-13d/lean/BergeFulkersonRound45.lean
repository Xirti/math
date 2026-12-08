import Lean

namespace BergeFulkerson.Round45

theorem dangerRowIsSpent (slack used : Nat)
    (cap : slack ≤ 2) (hit : used = 2) (safe : used ≤ slack) :
    slack = 2 ∧ slack - used = 0 := by
  omega

theorem spentRowsNeverRepeat (original current height : Nat)
    (earlier : current + 1 ≤ original) (safe : height ≤ current) :
    height ≤ original := by
  omega

theorem extraHitKeepsPeeling (r step degree remaining rows : Nat)
    (degreeAfterPeels : degree + step = 2 * r)
    (usedRows : remaining + step + 1 ≤ rows)
    (rowBound : rows ≤ 2 * r + 3)
    (notYetTwo : 2 < degree) :
    remaining < 2 * degree := by
  omega

theorem noUnitsAtHighDegree (s g t degree : Nat)
    (rowBound : s + g ≤ 3) (spent : t ≤ 2 * s)
    (early : 3 * s + 3 < 2 * degree) :
    2 * (2 * s - t) + t + g < 2 * degree := by
  omega

theorem oneUnitUntilDegreeThree (s g t degree : Nat)
    (rowBound : s + g ≤ 3) (spent : t ≤ 2 * s) (degreeBound : 4 ≤ degree) :
    2 * s - t + t + g < 2 * degree := by
  omega

def numberOfLateDegrees (s additionalRows : Nat) : Nat :=
  (3 * s + additionalRows) / 2 - 3

theorem unitBudgetAtDegreeThree (s g t : Nat)
    (rowBound : s + g ≤ 3) (spentInLateDegrees : t ≤ numberOfLateDegrees s 3) :
    t + g ≤ 3 := by
  unfold numberOfLateDegrees at spentInLateDegrees
  omega

theorem extraRowUnitBudget (s g t : Nat)
    (rowBound : s + g ≤ 4) (singleSaturationBound : s ≤ 3)
    (spentInLateDegrees : t ≤ numberOfLateDegrees s 4) :
    t + g ≤ 4 := by
  unfold numberOfLateDegrees at spentInLateDegrees
  omega

theorem nineRowsSufficeAtDegreeAtLeastThree (r rows : Nat)
    (degreeBound : 3 ≤ r) (rowBound : rows ≤ 9) :
    rows ≤ 2 * r + 3 := by
  omega

theorem tenRowsAtDegreeAtLeastFour (r rows : Nat)
    (degreeBound : 4 ≤ r) (rowBound : rows ≤ 10) :
    rows ≤ 2 * r + 3 := by
  omega

theorem cubicTenRowsDegreeFourChoice (spent units : Nat)
    (atMostTwo : spent ≤ 2) (unitsArePartOfSpent : units ≤ spent) :
    2 * (8 - spent) + 3 * units ≤ 18 := by
  omega

theorem cubicTenRowsLastPeel (used nextUnits : Nat)
    (usedAtMostTwo : used ≤ 2) (nextAtMostTwo : nextUnits ≤ 2) :
    used + nextUnits < 6 := by
  omega

theorem elevenRowsAtDegreeAtLeastFour (r rows : Nat)
    (degreeBound : 4 ≤ r) (rowBound : rows ≤ 11) :
    rows ≤ 2 * r + 3 := by
  omega

theorem elevenRowsForSmallSurplus (s g units : Nat)
    (surplusBound : s ≤ 2) (rows : s + g ≤ 5)
    (lateUnits : units ≤ numberOfLateDegrees s 5) :
    units + g ≤ 5 := by
  unfold numberOfLateDegrees at lateUnits
  omega

theorem cubicElevenRowsDegreeFourChoice (s g spent units : Nat)
    (unitsArePartOfSpent : units ≤ spent)
    (profile :
      (s = 3 ∧ g ≤ 2 ∧ spent ≤ 1) ∨
      (s = 4 ∧ g ≤ 1 ∧ spent ≤ 2) ∨
      (s = 5 ∧ g = 0 ∧ spent ≤ 3)) :
    2 * (2 * s - spent) + 3 * (units + g) < 24 := by
  omega

theorem cubicElevenRowsDegreeFiveHighSurplus (spent units : Nat)
    (atMostOne : spent ≤ 1) (unitsArePartOfSpent : units ≤ spent) :
    2 * (10 - spent) + 3 * units < 30 := by
  omega

end BergeFulkerson.Round45
