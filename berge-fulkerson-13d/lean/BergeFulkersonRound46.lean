import Lean

namespace BergeFulkerson.Round46

theorem looseRowKeepsEnoughSlack (slots initial cap spent remaining : Nat)
    (room : (slots + 1) * cap ≤ initial)
    (usage : spent ≤ slots * cap)
    (remainder : remaining = initial - spent) :
    cap ≤ remaining := by
  rw [Nat.add_mul, Nat.one_mul] at room
  omega

theorem fullNumberOfPeelsLeavesRoom (r slots : Nat)
    (degree : 3 ≤ r) (time : slots ≤ 2 * r - 3) :
    slots + 1 ≤ 2 * (r - 1) := by
  omega

theorem degreeEightEqualityHasNoFailure (degree spent : Nat)
    (late : 3 ≤ degree) (budget : spent ≤ 8 - degree) :
    spent < 2 * degree := by
  omega

theorem degreeFourAfterZeroChoice (spent units : Nat)
    (budget : spent ≤ 3) (unitsPartOfSpent : units ≤ spent) :
    2 * (8 - spent) + 3 * units ≤ 19 := by
  omega

theorem degreeThreeAfterBudgetedChoice (before next : Nat)
    (beforeBound : before ≤ 3) (nextBound : next ≤ 2) :
    before + next < 2 * 3 := by
  omega

theorem jumpDivisorForcesDouble (slack threshold : Nat)
    (positive : 1 ≤ slack) (jump : slack < threshold)
    (divides : threshold ∣ 2 * slack) : threshold = 2 * slack := by
  obtain ⟨multiple, factor⟩ := divides
  have one : multiple = 1 := by
    by_cases zero : multiple = 0
    · simp [zero] at factor
      omega
    · by_cases atLeastTwo : 2 ≤ multiple
      · have lower := Nat.mul_le_mul_left threshold atLeastTwo
        rw [← factor, Nat.mul_comm threshold 2] at lower
        omega
      · omega
  simpa [one] using factor.symm

theorem coarseJumpEqualityForcesSlackOne (slack threshold : Nat)
    (actual : threshold = 2 * slack)
    (coarse : threshold = slack + 1) :
    slack = 1 := by
  omega

theorem terminalCountControlsDegree (degree petersen : Nat)
    (categoryCount : 2 * degree ≤ 6 * petersen) :
    degree ≤ 3 * petersen := by
  omega

theorem aboveThreeNeedsAtLeastTwo (degree petersen : Nat)
    (categoryCount : 2 * degree ≤ 6 * petersen)
    (highDegree : 4 ≤ degree) :
    2 ≤ petersen := by
  omega

end BergeFulkerson.Round46
