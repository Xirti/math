import Lean

namespace BergeFulkersonRound95

theorem doubleCoverCountBound (aa ad dd cross : Int)
    (bothA bothD mixed : Int)
    (nonnegativeA : 0 ≤ bothA) (nonnegativeD : 0 ≤ bothD)
    (nonnegativeMixed : 0 ≤ mixed)
    (difference : aa - 2 * ad + dd = bothA + bothD - 2 * mixed)
    (crossBound : bothA + bothD + 2 * mixed ≤ cross) :
    -cross ≤ aa - 2 * ad + dd ∧ aa - 2 * ad + dd ≤ cross := by
  omega

theorem noCrossImpliesEqualLayerDifference (aa ad dd cross : Int)
    (lower : -cross ≤ aa - 2 * ad + dd)
    (upper : aa - 2 * ad + dd ≤ cross) (absent : cross = 0) :
    aa + dd = 2 * ad := by
  omega

theorem forestInterfaceShare (degreeSum internalCapacity share : Int)
    (total : degreeSum = internalCapacity + share) :
    share = degreeSum - internalCapacity := by
  omega

theorem synchronizedInternalEdges (crosses leftInternal rightInternal leftSize rightSize : Nat)
    (balanced : leftSize = rightSize)
    (leftDegree : leftSize = crosses + 2 * leftInternal)
    (rightDegree : rightSize = crosses + 2 * rightInternal) :
    leftInternal = rightInternal := by
  omega

theorem synchronizeThreePhases (scale a b c : Nat)
    (ha : a ≤ scale) (hc : c ≤ scale)
    (degreeOne : a + (scale - c) = scale)
    (degreeTwo : b + (scale - a) = scale) :
    a = b ∧ b = c := by
  omega

theorem cyclicAllocationDivisibility (n scale : Nat) (left right : Nat → Nat)
    (aligned : ∀ i, i < n → left i = right i)
    (shifted : ∀ i, i + 1 < n → left i = right (i + 1))
    (total : (((List.range n).map left).sum) = scale) : n ∣ scale := by
  have constant : ∀ i, i < n → left i = left 0 := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      intro hi
      have h₁ := aligned (i + 1) hi
      have h₂ := shifted i hi
      have h₃ := ih (by omega)
      omega
  have allSame : ∀ x ∈ (List.range n).map left, x = left 0 := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    exact constant i (List.mem_range.mp hi)
  have listEq : (List.range n).map left = List.replicate n (left 0) := by
    have h := List.eq_replicate_of_mem allSame
    simpa using h
  have replicateSum (k value : Nat) : (List.replicate k value).sum = k * value := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [List.replicate_succ, List.sum_cons, ih, Nat.succ_mul, Nat.add_comm]
  rw [listEq, replicateSum] at total
  exact ⟨left 0, total.symm⟩

theorem additiveAllocationDivisibility (s scale : Nat) (phase : Nat → Nat)
    (step : ∀ i, i < s → phase (i + 1) = phase i + phase 0)
    (total : phase s = scale) : s + 1 ∣ scale := by
  have formula : ∀ i, i ≤ s → phase i = (i + 1) * phase 0 := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      intro hi
      rw [step i (by omega), ih (by omega)]
      exact (Nat.succ_mul (i + 1) (phase 0)).symm
  exact ⟨phase 0, total.symm.trans (formula s (by omega))⟩

end BergeFulkersonRound95
