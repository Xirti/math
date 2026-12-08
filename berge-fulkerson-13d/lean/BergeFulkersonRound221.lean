import Lean

namespace BergeFulkerson.Round221

theorem earJointBudget (joints earPairs : Nat)
    (hanchors : 2 ≤ joints) (hear : 1 ≤ earPairs)
    (horder : 10 + 2 * joints + 2 * earPairs ≤ 18) :
    (joints = 2 ∧ earPairs = 1) ∨ (joints = 2 ∧ earPairs = 2) ∨
      (joints = 3 ∧ earPairs = 1) := by
  omega

theorem fullPathMiddleSizes (joints earPairs : Nat)
    (hanchors : 2 ≤ joints) (horder : 10 + 2 * joints + 2 * earPairs ≤ 18) :
    let middle := 6 + 2 * joints + 2 * earPairs
    middle = 10 ∨ middle = 12 ∨ middle = 14 := by
  omega

theorem twoPortMiddleSizes (joints : Nat) (hanchors : 2 ≤ joints)
    (horder : 10 + 2 * joints ≤ 16) :
    8 + 2 * joints = 12 ∨ 8 + 2 * joints = 14 := by
  omega

theorem residualDefectBalance (degreeSum cross leftInternal rightInternal : Nat)
    (hleft : 2 * leftInternal + cross + 1 = degreeSum)
    (hright : 2 * rightInternal + cross + 1 = degreeSum) :
    leftInternal = rightInternal := by
  omega

theorem extendResidualBipartition (firstPort secondPort : Bool)
    (hports : firstPort ≠ secondPort) :
    ∃ u v : Bool, u ≠ firstPort ∧ v ≠ secondPort ∧ u ≠ v := by
  cases firstPort <;> cases secondPort <;> simp_all

end BergeFulkerson.Round221
