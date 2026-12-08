import Lean

namespace BergeFulkerson.Round228

theorem zeroLabelAnchors (a b : Int) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hzero : a + b = 0) : a = 0 ∧ b = 0 := by
  omega

theorem integralSlotPropagates (a b label : Int)
    (hlabel : a + b = 2 * label) (ha : ∃ k : Int, a = 2 * k) :
    ∃ k : Int, b = 2 * k := by
  obtain ⟨k, hk⟩ := ha
  refine ⟨label - k, ?_⟩
  omega

theorem signedIntegerSumEven (xs : List Int)
    (h : ∀ x ∈ xs, ∃ k : Int, x = 2 * k) :
    ∃ k : Int, xs.sum = 2 * k := by
  induction xs with
  | nil => exact ⟨0, rfl⟩
  | cons x xs ih =>
    obtain ⟨a, ha⟩ := h x (by simp)
    obtain ⟨b, hb⟩ := ih (fun y hy => h y (by simp [hy]))
    exact ⟨a + b, by simp only [List.sum_cons, ha, hb]; omega⟩

theorem targetHalfOutsideSignedLattice (xs : List Int)
    (h : ∀ x ∈ xs, ∃ k : Int, x = 2 * k) (hTarget : xs.sum = 1) : False := by
  obtain ⟨k, hk⟩ := signedIntegerSumEven xs h
  omega

theorem fiveDegreePrivateCrossing (p q width : Nat)
    (hc : p = 4 * q + 1) (hp : 5 ≤ p) (hwidth : width = 5 + 2 * q)
    (hmatching : p ≤ width) : p = 5 ∨ p = 9 := by
  omega

theorem doublePairPrivateCrossing (p q width : Nat)
    (hc : p = 4 * q + 1) (hp : 5 ≤ p) (hwidth : width = 5 + 2 * q)
    (hmatching : p + 2 ≤ width) : p = 5 := by
  omega

theorem coveringPairCannotSeeFiveHalfSlots (a b : Nat)
    (ha : a ≤ 2) (hb : b ≤ 2) (h : 5 ≤ a + b) : False := by
  omega

theorem oneHeavyBudget (expansion slots : Nat)
    (hslots : 14 ≤ slots) (hcapacity : slots + 2 * expansion = 16) :
    expansion = 0 ∨ expansion = 1 := by
  omega

theorem twoUnitComponents (three four unitEdges trees : Nat)
    (hc : 3 ≤ three) (hd : three ≤ four) (hv : three + four = 7)
    (he : unitEdges = 5 ∨ unitEdges = 6) (ht : trees + unitEdges = 7) :
    three = 3 ∧ four = 4 ∧ (trees = 1 ∨ trees = 2) := by
  omega

end BergeFulkerson.Round228
