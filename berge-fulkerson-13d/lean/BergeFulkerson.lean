import Lean

namespace BergeFulkerson

structure Multigraph (V E : Type) where
  vertices : List V
  edges : List E
  left : E → V
  right : E → V
  verticesNodup : vertices.Nodup
  edgesNodup : edges.Nodup
  endpoints : ∀ e ∈ edges, left e ∈ vertices ∧ right e ∈ vertices ∧ left e ≠ right e

variable {V E : Type} [DecidableEq V] [DecidableEq E]

def Multigraph.incident (G : Multigraph V E) (v : V) (e : E) : Bool :=
  decide (G.left e = v ∨ G.right e = v)

def Multigraph.degree (G : Multigraph V E) (v : V) : Nat :=
  (G.edges.filter (G.incident v)).length

def Multigraph.cut (G : Multigraph V E) (shore : List V) : List E :=
  G.edges.filter fun e => shore.contains (G.left e) != shore.contains (G.right e)

def Multigraph.IsRGraph (G : Multigraph V E) (r : Nat) : Prop :=
  (∀ v ∈ G.vertices, G.degree v = r) ∧
  ∀ shore : List V, shore.Nodup → (∀ v ∈ shore, v ∈ G.vertices) →
    shore.length % 2 = 1 → r ≤ (G.cut shore).length

def Multigraph.IsPerfectMatching (G : Multigraph V E) (matching : List E) : Prop :=
  matching.Nodup ∧ (∀ e ∈ matching, e ∈ G.edges) ∧
  ∀ v ∈ G.vertices, (matching.filter (G.incident v)).length = 1

def Multigraph.HasDoubleCover (G : Multigraph V E) : Prop :=
  ∃ matchings : List (List E),
    (∀ m ∈ matchings, G.IsPerfectMatching m) ∧
    ∀ e ∈ G.edges, (matchings.filter fun m => m.contains e).length = 2

def GeneralizedConjecture : Prop :=
  ∀ (V E : Type) [DecidableEq V] [DecidableEq E] (G : Multigraph V E) (r : Nat),
    G.IsRGraph r → G.HasDoubleCover

theorem Multigraph.hasDoubleCover_of_no_edges (G : Multigraph V E)
    (h : G.edges = []) : G.HasDoubleCover := by
  exact ⟨[], by simp, by simp [h]⟩

theorem Multigraph.hasDoubleCover_of_degree_zero (G : Multigraph V E)
    (h : ∀ v ∈ G.vertices, G.degree v = 0) : G.HasDoubleCover := by
  apply G.hasDoubleCover_of_no_edges
  cases he : G.edges with
  | nil => rfl
  | cons e es =>
    have hmem : e ∈ G.edges := by simp [he]
    have hdeg := h (G.left e) (G.endpoints e hmem).1
    simp [Multigraph.degree, Multigraph.incident, he] at hdeg

theorem Multigraph.hasDoubleCover_of_degree_one (G : Multigraph V E)
    (h : ∀ v ∈ G.vertices, G.degree v = 1) : G.HasDoubleCover := by
  have perfect : G.IsPerfectMatching G.edges := ⟨G.edgesNodup, fun _ he => he, h⟩
  refine ⟨[G.edges, G.edges], ?_, ?_⟩
  · simpa using perfect
  · intro e he
    simp [List.contains_iff_mem, he]

universe u

variable {ι : Type u}

def negativePart (x : Int) : Int :=
  if x < 0 then -x else 0

theorem negativePart_superadd (x u v : Int)
    (h : (0 ≤ u ∧ 0 ≤ v) ∨ (u ≤ 0 ∧ v ≤ 0)) :
    negativePart (x + u + v) + negativePart x ≥
      negativePart (x + u) + negativePart (x + v) := by
  rcases h with ⟨hu, hv⟩ | ⟨hu, hv⟩ <;>
    unfold negativePart <;> split <;> split <;> split <;> split <;> omega

def debt (indices : List ι) (z : ι → Int) : Int :=
  (indices.map fun i => negativePart (z i)).sum

theorem debt_superadd (indices : List ι) (z u v : ι → Int)
    (h : ∀ i, (0 ≤ u i ∧ 0 ≤ v i) ∨ (u i ≤ 0 ∧ v i ≤ 0)) :
    debt indices (fun i => z i + u i + v i) + debt indices z ≥
      debt indices (fun i => z i + u i) + debt indices (fun i => z i + v i) := by
  induction indices with
  | nil => simp [debt]
  | cons i indices ih =>
    have hi := negativePart_superadd (z i) (u i) (v i) (h i)
    simp only [debt, List.map_cons, List.sum_cons] at ih ⊢
    omega

def totalMove : List (ι → Int) → ι → Int
  | [], _ => 0
  | g :: gs, i => g i + totalMove gs i

private theorem totalMove_nonneg (moves : List (ι → Int)) (i : ι)
    (h : ∀ g ∈ moves, 0 ≤ g i) : 0 ≤ totalMove moves i := by
  induction moves with
  | nil => simp [totalMove]
  | cons g gs ih =>
    have hg := h g (by simp)
    have hs := ih (fun f hf => h f (by simp [hf]))
    simp only [totalMove]
    omega

private theorem totalMove_nonpos (moves : List (ι → Int)) (i : ι)
    (h : ∀ g ∈ moves, g i ≤ 0) : totalMove moves i ≤ 0 := by
  induction moves with
  | nil => simp [totalMove]
  | cons g gs ih =>
    have hg := h g (by simp)
    have hs := ih (fun f hf => h f (by simp [hf]))
    simp only [totalMove]
    omega

theorem debt_le_after_conformal_moves (indices : List ι) (z : ι → Int)
    (moves : List (ι → Int))
    (sign : ∀ i, (∀ g ∈ moves, 0 ≤ g i) ∨ (∀ g ∈ moves, g i ≤ 0))
    (localMin : ∀ g ∈ moves, debt indices z ≤ debt indices (fun i => z i + g i)) :
    debt indices z ≤ debt indices (fun i => z i + totalMove moves i) := by
  induction moves with
  | nil => simp [totalMove]
  | cons g gs ih =>
    have tailSign : ∀ i, (∀ f ∈ gs, 0 ≤ f i) ∨ (∀ f ∈ gs, f i ≤ 0) := by
      intro i
      rcases sign i with hi | hi
      · exact Or.inl fun f hf => hi f (by simp [hf])
      · exact Or.inr fun f hf => hi f (by simp [hf])
    have tailMin := ih tailSign (fun f hf => localMin f (by simp [hf]))
    have headMin := localMin g (by simp)
    have combined := debt_superadd indices z g (totalMove gs) (by
      intro i
      rcases sign i with hi | hi
      · exact Or.inl ⟨hi g (by simp), totalMove_nonneg gs i (by
          intro f hf
          exact hi f (by simp [hf]))⟩
      · exact Or.inr ⟨hi g (by simp), totalMove_nonpos gs i (by
          intro f hf
          exact hi f (by simp [hf]))⟩)
    simp only [totalMove, ← Int.add_assoc]
    omega

theorem exists_improving_move (indices : List ι) (z : ι → Int)
    (moves : List (ι → Int))
    (sign : ∀ i, (∀ g ∈ moves, 0 ≤ g i) ∨ (∀ g ∈ moves, g i ≤ 0))
    (improves : debt indices (fun i => z i + totalMove moves i) < debt indices z) :
    ∃ g ∈ moves, debt indices (fun i => z i + g i) < debt indices z := by
  classical
  by_cases h : ∃ g ∈ moves, debt indices (fun i => z i + g i) < debt indices z
  · exact h
  · have localMin : ∀ g ∈ moves, debt indices z ≤ debt indices (fun i => z i + g i) := by
      intro g hg
      by_cases hd : debt indices (fun i => z i + g i) < debt indices z
      · exact False.elim (h ⟨g, hg, hd⟩)
      · omega
    have bound := debt_le_after_conformal_moves indices z moves sign localMin
    omega

private theorem length_le_sum_of_positive (counts : List Nat)
    (positive : ∀ k ∈ counts, 1 ≤ k) : counts.length ≤ counts.sum := by
  induction counts with
  | nil => simp
  | cons k ks ih =>
    have headPositive := positive k (by simp)
    have tailBound := ih (fun j hj => positive j (by simp [hj]))
    simp only [List.length_cons, List.sum_cons]
    omega

theorem odd_cut_is_crossed (shore internal crossing : Nat)
    (count : shore = 2 * internal + crossing) (odd : shore % 2 = 1) :
    crossing % 2 = 1 ∧ 1 ≤ crossing := by
  omega

theorem all_cross_once_of_tight_sum (counts : List Nat)
    (positive : ∀ k ∈ counts, 1 ≤ k) (tight : counts.sum = counts.length) :
    ∀ k ∈ counts, k = 1 := by
  induction counts with
  | nil => simp
  | cons k ks ih =>
    have headPositive := positive k (by simp)
    have tailPositive : ∀ j ∈ ks, 1 ≤ j := fun j hj => positive j (by simp [hj])
    have tailBound := length_le_sum_of_positive ks tailPositive
    simp only [List.sum_cons, List.length_cons] at tight
    have headOne : k = 1 := by omega
    have tailTight : ks.sum = ks.length := by omega
    intro j hj
    rcases List.mem_cons.mp hj with rfl | hj
    · exact headOne
    · exact ih tailPositive tailTight j hj

theorem residue_nonnegative (q s k D z y : Int)
    (hD : 0 ≤ D) (hs : 0 ≤ s) (hsk : s < k)
    (hq : (k - 1) * D ≤ q) (hz : -D ≤ z) (hy : 1 ≤ y) :
    0 ≤ q * y + s * z := by
  have hk : 0 ≤ k - 1 := by omega
  have hq0 := Int.le_trans (Int.mul_nonneg hk hD) hq
  have hy' := Int.mul_le_mul_of_nonneg_left hy hq0
  have hz' := Int.mul_le_mul_of_nonneg_left hz hs
  have hs' := Int.mul_le_mul_of_nonneg_right (show s ≤ k - 1 by omega) hD
  simp only [Int.mul_one, Int.mul_neg] at hy' hz'
  omega

theorem binary_hole_obstruction (t₁ t₂ t₃ u₁ u₂ u₃ p q : Int)
    (h₁ : t₁ + t₂ + u₁ + u₂ = 2)
    (h₂ : t₁ + t₃ + u₁ + u₂ = 2)
    (h₃ : t₂ + t₃ + u₁ + u₂ = 2)
    (h₄ : t₁ + t₂ + u₁ + u₃ = 2)
    (h₅ : t₁ + t₂ + u₂ + u₃ = 2)
    (hp : p + u₁ + u₂ + u₃ = 2) (hq : q + t₁ + t₂ + t₃ = 2)
    (pNonneg : 0 ≤ p) (qNonneg : 0 ≤ q) : False := by
  omega

end BergeFulkerson
