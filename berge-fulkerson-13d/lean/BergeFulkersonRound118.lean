import Lean

namespace BergeFulkersonRound118

theorem rankOneProtection {n : Nat} (coordinates relation : Fin n → Int)
    (anchor : Fin n) (scalar : Int)
    (inKernelLine : ∀ i, coordinates i % 3 = (scalar * relation i) % 3)
    (anchorRelation : relation anchor = 1 ∨ relation anchor = -1)
    (anchorDivisible : coordinates anchor % 3 = 0) :
    ∀ i, coordinates i % 3 = 0 := by
  have anchorEquation := inKernelLine anchor
  have scalarDivisible : scalar % 3 = 0 := by
    rcases anchorRelation with h | h
    · simpa [h, anchorDivisible] using anchorEquation.symm
    · rw [h] at anchorEquation
      simp only [Int.mul_neg, Int.mul_one] at anchorEquation
      omega
  intro i
  rw [inKernelLine, Int.mul_emod, scalarDivisible]
  simp

theorem uniformProtectedResidues {n : Nat} (coordinates relation : Fin n → Int)
    (i j : Fin n) (scalar : Int)
    (inKernelLine : ∀ k, coordinates k % 3 = (scalar * relation k) % 3)
    (first : relation i = 1) (second : relation j = 1) :
    coordinates i % 3 = coordinates j % 3 := by
  rw [inKernelLine, inKernelLine, first, second]

theorem fourColumnsResidueCounts (p m : Int)
    (nonneg : 0 ≤ p ∧ 0 ≤ m) (bound : p + m ≤ 4)
    (divisible : (p-m) % 3 = 0) :
    (p = m ∧ p ≤ 2) ∨ (p = 3 ∧ m = 0) ∨ (p = 0 ∧ m = 3) := by omega

theorem smallBalancedResidue (r : Int) (bound : -2 ≤ r ∧ r ≤ 2)
    (divisible : r % 3 = 0) : r = 0 := by omega

theorem threeBitsInZeroResidue (a b c : Int)
    (bits : 0 ≤ a ∧ a ≤ 1 ∧ 0 ≤ b ∧ b ≤ 1 ∧ 0 ≤ c ∧ c ≤ 1)
    (divisible : (a+b+c) % 3 = 0) : a = b ∧ b = c := by omega

theorem activeCoefficient (alpha gamma residue used : Int)
    (largeCoordinate : alpha = residue)
    (activePort : 3 * used = alpha + (3*gamma - residue)) : gamma = used := by
  omega

theorem otherCarrierOffFacet (s a b c d e f p : Int)
    (nonneg : 0 ≤ s ∧ 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ d ∧ 0 ≤ e ∧ 0 ≤ f)
    (violation : c ≥ a + b + 2*e + 2*f + 1)
    (otherFormula : 3*p = s-a-b+2*c+5*d-4*e-4*f) : 0 < p := by
  omega

theorem firstResidueComplement (s t g gamma x p : Int)
    (difference : s=t+3*g) (weighted : x=t+2*g) (row : p=g+gamma) :
    2*x=s+p+(t-gamma) := by omega

theorem secondResidueComplement (t g gamma x p : Int)
    (weighted : x=t+2*g) (row : p=2*g+gamma) : 2*x=2*p+2*(t-gamma) := by
  omega

theorem thirdGroupAfterSwitch (numerator : Int)
    (bound : 1 ≤ numerator ∧ numerator ≤ 3)
    (plane : (numerator - 2*(1+1)) % 3 = 0) : numerator = 1 := by omega

end BergeFulkersonRound118
