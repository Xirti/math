import Lean

namespace BergeFulkerson.Round204

/-- A row uses either zero or two edges entering a two-vertex layer. -/
theorem countTwoPerUsed (uses : List Nat)
    (h : ∀ n ∈ uses, n = 0 ∨ n = 2) :
    uses.sum = 2 * (uses.filter (· != 0)).length := by
  induction uses with
  | nil => simp
  | cons n rest ih =>
    have head := h n (by simp)
    have tail : ∀ m ∈ rest, m = 0 ∨ m = 2 := by
      intro m hm
      exact h m (by simp [hm])
    have restCount := ih tail
    rcases head with rfl | rfl
    · simp [restCount]
    · simp [restCount]
      omega

theorem twoVertexLayerConsumers (uses : List Nat) (capacity : Nat)
    (h : ∀ n ∈ uses, n = 0 ∨ n = 2) (hc : uses.sum = 2 * capacity) :
    (uses.filter (· != 0)).length = capacity := by
  have := countTwoPerUsed uses h
  omega

/-- The inequalities use untruncated counts for the unmatched layers. -/
theorem reuseBound (pairs distance layers reused nullity rows : Nat)
    (hlayers : 2 * distance + 1 ≤ pairs + layers)
    (hpath : nullity + reused ≤ distance)
    (hrows : 4 * layers ≤ rows + 8 * reused) :
    8 * nullity + 4 ≤ rows + 4 * pairs := by
  omega

theorem degreeBound (r d pairs nullity rows : Nat)
    (hpairs : pairs + 2 ≤ d)
    (hrank : 2 * r + 1 ≤ d + nullity)
    (hrows : rows + 2 = 2 * r)
    (hreuse : 8 * nullity + 4 ≤ rows + 4 * pairs) :
    7 * r + 11 ≤ 6 * d := by
  omega

theorem degreeBoundWithoutTwoFullRows (r d : Nat)
    (hd : 5 ≤ d) (h : 2 * r ≤ d) : 7 * r + 11 ≤ 6 * d := by
  omega

theorem thirteenDegreeBound (r : Nat) (h : 7 * r + 11 ≤ 6 * 13) : r ≤ 9 := by
  omega

theorem nineDegreeCases (pairs nullity : Nat)
    (hpairs : pairs ≤ 11) (hnullity : 6 ≤ nullity)
    (hreuse : 8 * nullity + 4 ≤ 16 + 4 * pairs) :
    9 ≤ pairs ∧ (nullity = 6 ∨ (nullity = 7 ∧ pairs = 11)) := by
  omega

end BergeFulkerson.Round204
