import Lean

namespace BergeFulkerson.Round225

theorem omittedUnitOppositeSigns (first second : Int)
    (hfirst : first ≠ 0) (hzero : first + second = 0) :
    (first < 0 ∧ 0 < second) ∨ (0 < first ∧ second < 0) := by
  omega

theorem evenNumeratorCannotFill (numerator denominator : Nat)
    (heven : numerator % 2 = 0) (hodd : denominator % 2 = 1) :
    numerator ≠ denominator := by
  omega

theorem oldEndpointNumeratorEven (maximum old : Nat)
    (hmax : maximum % 2 = 1) (hold : old % 2 = 1)
    (hle : old ≤ maximum) :
    (maximum - old) % 2 = 0 ∧ maximum - old < maximum := by
  omega

theorem supportDeficitAfterInsertion (slots support added codimension : Nat)
    (hadded : added ≤ codimension + 1) (hremoved : support + 1 ≤ slots + added)
    (hnoninteger : slots < support) :
    1 ≤ support - slots ∧ support - slots ≤ codimension := by
  omega

theorem residualDeficit (initialRank slots fixed residualRank residualDegree defect : Nat)
    (hdefect : initialRank = slots + defect)
    (hrank : residualRank + fixed ≤ initialRank)
    (hdegree : residualDegree + fixed = slots) :
    residualRank ≤ residualDegree + defect := by
  omega

theorem privateCutSmallDeficit (degree numerator defect : Nat)
    (hbound : degree ≤ numerator * defect)
    (hcut : 2 * numerator + 1 ≤ defect) (hdefect : defect ≤ 3) :
    degree ≤ 3 := by
  have hn : numerator ≤ 1 := by omega
  have hcases : numerator = 0 ∨ numerator = 1 := by omega
  rcases hcases with h | h
  · simp [h] at hbound
    omega
  · simp [h] at hbound
    omega

theorem unsafeFourCutExhaustion (width restored used : Nat)
    (hwidth : 6 ≤ width) (hremain : restored = 2)
    (hnormal : width = restored + used) (hused : used ≤ 4) :
    width = 6 ∧ used = 4 := by
  omega

end BergeFulkerson.Round225
