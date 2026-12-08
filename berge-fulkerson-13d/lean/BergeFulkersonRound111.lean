import Lean

namespace BergeFulkersonRound111

theorem shortRelationColumn (positive negative : Int)
    (bounds : 0 ≤ positive ∧ positive ≤ 3 ∧ 0 ≤ negative ∧ negative ≤ 3)
    (divisible : (positive - negative) % 3 = 0) :
    positive = negative ∨ (positive = 3 ∧ negative = 0) ∨
      (positive = 0 ∧ negative = 3) := by omega

theorem unevenComponentsAgree (a b delta : Int)
    (deltaRange : delta = -4 ∨ delta = -2 ∨ delta = 2 ∨ delta = 4)
    (ledger : (delta * (a-b)) % 3 = 0) :
    a % 3 = b % 3 := by
  rcases deltaRange with h | h | h | h <;> rw [h] at ledger <;> omega

theorem uniformResidueLedger (x large small exceptional result : Int)
    (original : 3*x = 2*large+small)
    (adjusted : 3*result=3*exceptional+large-small) :
    2*x=large+small-exceptional+result := by omega

theorem commonCoordinateCannotBeTwo (entry shift : Int)
    (entryNonneg : 0 ≤ entry) (shiftPos : 1 ≤ shift)
    (unitCapacity : entry+2*shift ≤ 1) : False := by omega

theorem twoGroupsFractional (a b weight : Int)
    (coord : a = 1 ∨ a = 2) (other : 0 ≤ b ∧ b ≤ 3)
    (weights : weight = 2 ∨ weight = 4)
    (ledger : weight*a+(6-weight)*b=6) :
    a=1 ∧ b=1 := by
  rcases weights with h | h <;> rw [h] at ledger <;> omega

end BergeFulkersonRound111
