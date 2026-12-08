import Lean

namespace BergeFulkerson.Round29

private def opposite (label : Fin 3) : Fin 3 :=
  if label = 1 then 2 else if label = 2 then 1 else 0

private def normalized (phase : Bool) (label : Fin 3) : Fin 3 :=
  if phase then opposite label else label

private instance decidableExistsLabel (p : Fin 3 → Prop) [DecidablePred p] :
    Decidable (∃ label, p label) :=
  decidable_of_iff (¬ ∀ label, ¬ p label) (by
    constructor
    · intro missingUniversal
      apply Classical.byContradiction
      intro missingWitness
      exact missingUniversal (fun label holds => missingWitness ⟨label, holds⟩)
    · rintro ⟨label, holds⟩ universal
      exact universal label holds)

theorem activity_becomes_inequality_after_alternating_sign :
    ∀ (phase : Bool) (left right : Fin 3),
      (right ≠ opposite left) ↔ (normalized (!phase) right ≠ normalized phase left) := by
  decide

theorem two_edge_track_with_odd_center_requires_distinct_ends :
    ∀ left right : Fin 3,
      (∃ middle : Fin 3,
        (middle = opposite left ∧ right ≠ opposite middle) ∨
        (middle ≠ opposite left ∧ right = opposite middle)) ↔ right ≠ left := by
  decide

private theorem canAvoidTwo :
    ∀ a b : Fin 3, ∃ c : Fin 3, c ≠ a ∧ c ≠ b := by
  decide

private def properWalk : Nat → Fin 3 → Fin 3 → Prop
  | 0, a, b => a = b
  | n + 1, a, b => ∃ c, c ≠ a ∧ properWalk n c b

private theorem properWalk_two (left right : Fin 3) : properWalk 2 left right := by
  obtain ⟨middle, differentLeft, differentRight⟩ := canAvoidTwo left right
  exact ⟨middle, differentLeft, right, Ne.symm differentRight, rfl⟩

private theorem properWalk_long (extra : Nat) (left right : Fin 3) :
    properWalk (extra + 2) left right := by
  induction extra generalizing left with
  | zero => exact properWalk_two left right
  | succ extra ih =>
    obtain ⟨next, different, _⟩ := canAvoidTwo left left
    exact ⟨next, different, ih next⟩

private def normalizedPath : List Bool → Fin 3 → Fin 3 → Prop
  | [], a, b => a = b
  | active :: rest, a, b =>
    ∃ c, (if active then c ≠ a else c = a) ∧ normalizedPath rest c b

private theorem contract_inactive_edges (edges : List Bool) (left right : Fin 3) :
    normalizedPath edges left right ↔ properWalk (edges.count true) left right := by
  induction edges generalizing left with
  | nil => rfl
  | cons active rest ih =>
    cases active
    · simp [normalizedPath, List.count_cons, ih]
    · simp [normalizedPath, List.count_cons, properWalk, ih]

theorem any_two_endpoint_labels_on_a_path_with_two_active_edges
    (edges : List Bool) (left right : Fin 3) (enough : 2 ≤ edges.count true) :
    normalizedPath edges left right := by
  have count : edges.count true - 2 + 2 = edges.count true := by omega
  apply (contract_inactive_edges edges left right).2
  rw [← count]
  exact properWalk_long (edges.count true - 2) left right

theorem four_branches_cannot_have_pairwise_distinct_labels :
    ¬ ∃ a b c d : Fin 3, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
  decide

end BergeFulkerson.Round29
