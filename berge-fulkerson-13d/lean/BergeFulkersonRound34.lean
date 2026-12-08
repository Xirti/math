import Lean

namespace BergeFulkerson.Round34

theorem overlap_saturates_degree_budget
    (degreeTwo omitted shared : Nat)
    (atLeastSix : 6 ≤ degreeTwo)
    (atMostFourOmitted : omitted ≤ 4)
    (atMostTwoShared : shared ≤ 2)
    (partition : degreeTwo = omitted + shared) :
    degreeTwo = 6 ∧ omitted = 4 ∧ shared = 2 := by
  omega

def flipFirst (bits : Bool × Bool) : Bool × Bool :=
  (!bits.1, bits.2)

def complement (bits : Bool × Bool) : Bool × Bool :=
  (!bits.1, !bits.2)

theorem flipped_complementary_code_leaves_the_pair (bits : Bool × Bool) :
    flipFirst bits ≠ bits ∧ flipFirst bits ≠ complement bits := by
  rcases bits with ⟨first, second⟩
  cases first <;> cases second <;> decide

theorem complementary_pair_not_invariant
    (firstCode secondCode : Bool × Bool)
    (opposite : secondCode = complement firstCode) :
    ¬ (flipFirst firstCode = firstCode ∨ flipFirst firstCode = secondCode) := by
  subst secondCode
  exact fun invariant => invariant.elim
    (flipped_complementary_code_leaves_the_pair firstCode).1
    (flipped_complementary_code_leaves_the_pair firstCode).2

end BergeFulkerson.Round34
