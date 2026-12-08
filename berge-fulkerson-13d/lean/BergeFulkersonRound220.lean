import Lean

namespace BergeFulkerson.Round220

def pathStates : List (Nat × Nat × Nat × Nat × Nat) :=
  [2, 4, 6].flatMap fun n14 =>
    (List.range (7 - n14)).flatMap fun n0 =>
      (List.range (7 - n14 - n0)).flatMap fun n12 =>
        (List.range (7 - n14 - n0 - n12)).filterMap fun n34 =>
          let nAll := 6 - n14 - n0 - n12 - n34
          if n0 % 2 = n12 % 2 ∧ n12 % 2 = n34 % 2 ∧
            n34 % 2 = nAll % 2 ∧
            (0 < n12 ∧ 0 < n34 ∨ 0 < n12 ∧ 0 < nAll ∨ 0 < n34 ∧ 0 < nAll)
          then some (n0, n12, n14, n34, nAll)
          else none

theorem exactPathStates : pathStates =
    [(0, 0, 2, 2, 2), (0, 2, 2, 0, 2), (0, 2, 2, 2, 0), (1, 1, 2, 1, 1)] := by
  decide

theorem pathStateExhaustive (n0 n12 n14 n34 nAll : Nat)
    (htotal : n0 + n12 + n14 + n34 + nAll = 6)
    (h14 : 0 < n14 ∧ n14 % 2 = 0)
    (hparity : n0 % 2 = n12 % 2 ∧ n12 % 2 = n34 % 2 ∧ n34 % 2 = nAll % 2)
    (hrank : 0 < n12 ∧ 0 < n34 ∨ 0 < n12 ∧ 0 < nAll ∨ 0 < n34 ∧ 0 < nAll) :
    n14 = 2 ∧
      ((n0 = 0 ∧ n12 = 0 ∧ n34 = 2 ∧ nAll = 2) ∨
       (n0 = 0 ∧ n12 = 2 ∧ n34 = 0 ∧ nAll = 2) ∨
       (n0 = 0 ∧ n12 = 2 ∧ n34 = 2 ∧ nAll = 0) ∨
       (n0 = 1 ∧ n12 = 1 ∧ n34 = 1 ∧ nAll = 1)) := by
  by_cases heven : n0 % 2 = 0
  · rcases hrank with h | h | h
    · have hn : n14 = 2 := by omega
      exact ⟨hn, Or.inr (Or.inr (Or.inl (by omega)))⟩
    · have hn : n14 = 2 := by omega
      exact ⟨hn, Or.inr (Or.inl (by omega))⟩
    · have hn : n14 = 2 := by omega
      exact ⟨hn, Or.inl (by omega)⟩
  · have hn : n14 = 2 := by omega
    exact ⟨hn, Or.inr (Or.inr (Or.inr (by omega)))⟩

theorem triangleJointBudget (j middle excess : Nat)
    (hjoint : 2 ≤ j) (hsize : middle + 4 = 12 + 2 * j)
    (hbudget : middle + excess = 14) :
    (j = 2 ∧ middle = 12 ∧ excess = 2) ∨
      (j = 3 ∧ middle = 14 ∧ excess = 0) := by
  omega

theorem triangleLoad (unused single triple : Nat)
    (hodd : unused = 0) (hrows : unused + single + triple = 6)
    (huse : single + 3 * triple = 6) : triple = 0 := by
  omega

end BergeFulkerson.Round220
