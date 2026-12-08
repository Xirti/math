import Lean

namespace BergeFulkersonRound124

theorem commonStarCorner (size : Nat) (twoDirections : 2 ≤ size)
    (fixed : Nat → Nat → Bool)
    (agreement : ∀ i j p, i < size → j < size → p < size →
      i ≠ p → j ≠ p → fixed i p = fixed j p) :
    ∃ corner : Nat → Bool, ∀ i p, i < size → p < size →
      i ≠ p → fixed i p = corner p := by
  let reference (p : Nat) := if p = 0 then 1 else 0
  refine ⟨fun p => fixed (reference p) p, ?_⟩
  intro i p hi hp hip
  have hr : reference p < size ∧ reference p ≠ p := by
    by_cases hz : p = 0
    · simp [reference, hz]
      omega
    · simp [reference, hz]
      omega
  exact agreement i (reference p) p hi hr.1 hp hip hr.2

def starLeaf (corner : Nat → Bool) (axis bit : Nat) : Bool :=
  if axis = bit then !corner bit else corner bit

theorem starLeavesDistinct (corner : Nat → Bool) (i j : Nat) (distinct : i ≠ j) :
    starLeaf corner i ≠ starLeaf corner j := by
  intro same
  have atAxis := congrFun same i
  cases value : corner i <;>
    simp [starLeaf, Ne.symm distinct, value] at atAxis

theorem starLeafAwayFromTerminals {Vertex : Type} (a b c source sink : Vertex)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    (a ≠ source ∧ a ≠ sink) ∨ (b ≠ source ∧ b ≠ sink) ∨
      (c ≠ source ∧ c ≠ sink) := by
  classical
  by_cases ha : a ≠ source ∧ a ≠ sink
  · exact Or.inl ha
  by_cases hb : b ≠ source ∧ b ≠ sink
  · exact Or.inr (Or.inl hb)
  have atTerminals (vertex : Vertex) (h : ¬ (vertex ≠ source ∧ vertex ≠ sink)) :
      vertex = source ∨ vertex = sink := by
    by_cases hs : vertex = source
    · exact Or.inl hs
    · by_cases ht : vertex = sink
      · exact Or.inr ht
      · exact False.elim (h ⟨hs, ht⟩)
  rcases atTerminals a ha with hs | ht
  · rcases atTerminals b hb with js | jt
    · exact False.elim (ab (hs.trans js.symm))
    · exact Or.inr (Or.inr ⟨fun h => ac (hs.trans h.symm), fun h => bc (jt.trans h.symm)⟩)
  · rcases atTerminals b hb with js | jt
    · exact Or.inr (Or.inr ⟨fun h => bc (js.trans h.symm), fun h => ac (ht.trans h.symm)⟩)
    · exact False.elim (ab (ht.trans jt.symm))

theorem threeOddBlockBudget (oddBlocks edges bitChanges : Nat)
    (blockCount : oddBlocks = 6) (degreeCount : oddBlocks ≤ 2 * edges)
    (edgeCount : edges ≤ bitChanges) (budget : bitChanges = 3) :
    edges = 3 := by omega

theorem largerOddBlockBudget (k : Nat) (atLeastFour : 4 ≤ k) :
    k < 2 ^ (k - 1) - 1 := by
  have inductionBound (j : Nat) : j + 4 < 2 ^ (j + 3) - 1 := by
    induction j with
    | zero => decide
    | succ j ih =>
      have step : 2 ^ (j + 1 + 3) = 2 ^ (j + 3) * 2 := by
        rw [show j + 1 + 3 = (j + 3) + 1 by omega, Nat.pow_succ]
      rw [show j.succ + 3 = j + 1 + 3 by omega, step]
      omega
  have h := inductionBound (k - 4)
  rw [show k - 4 + 4 = k by omega, show k - 4 + 3 = k - 1 by omega] at h
  exact h

theorem fiveDegreeOrderContradiction (n center leaf₁ leaf₂ leaf₃ : Nat)
    (centers : 6 ≤ center)
    (leaves : 6 ≤ leaf₁ ∧ 6 ≤ leaf₂ ∧ 6 ≤ leaf₃)
    (distinctEndpoints : center + leaf₁ + leaf₂ + leaf₃ + 2 ≤ n) :
    26 ≤ n := by omega

theorem evenRemainderIsZero (weight : Int)
    (even : weight % 2 = 0) (bounds : -1 ≤ weight ∧ weight ≤ 1) :
    weight = 0 := by omega

end BergeFulkersonRound124
