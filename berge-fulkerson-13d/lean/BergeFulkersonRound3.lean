import Lean

namespace BergeFulkerson.Round3

theorem unique_risk_center {V : Type} (light : V → V → Prop)
    (a b c d e f : V)
    (aDegree : ∀ v, light a v → v = c ∨ v = d)
    (bDegree : ∀ v, light b v → v = c ∨ v = d)
    (aCross : light a e) (bCross : light b f)
    (aOutside : e ≠ c) (bOutside : f ≠ c)
    (crossDistinct : e ≠ f) : False := by
  have h₁ : e = d := (aDegree e aCross).resolve_left aOutside
  have h₂ : f = d := (bDegree f bCross).resolve_left bOutside
  exact crossDistinct (h₁.trans h₂.symm)

theorem six_risks_union_bound (mass : Nat) (bad : List Nat)
    (lengthBound : bad.length ≤ 6)
    (eachBound : ∀ a ∈ bad, 8 * a ≤ mass) (positive : 0 < mass) :
    bad.sum < mass := by
  have scaled : ∀ xs : List Nat, (∀ a ∈ xs, 8 * a ≤ mass) →
      8 * xs.sum ≤ xs.length * mass := by
    intro xs
    induction xs with
    | nil => simp
    | cons a xs ih =>
      intro h
      have hhead := h a (by simp)
      have htail := ih (fun b hb => h b (by simp [hb]))
      simp only [List.sum_cons, List.length_cons, Nat.mul_add, Nat.succ_mul]
      omega
  have h₁ := scaled bad eachBound
  have h₂ := Nat.mul_le_mul_right mass lengthBound
  omega

theorem peel_with_light_budget (original remaining heavyUsed lightUsed r : Nat)
    (cutIdentity : original = remaining + heavyUsed + lightUsed)
    (heavySurvives : heavyUsed ≤ remaining)
    (cutLower : r + 2 ≤ original)
    (tooSmall : remaining < r - 1)
    (sameParity : remaining % 2 = (r - 1) % 2)
    (smallDegree : r = 4 ∨ r = 5)
    (budget : (r = 4 → lightUsed ≤ 3) ∧ (r = 5 → lightUsed ≤ 2)) : False := by
  rcases smallDegree with hr | hr
  · have h := budget.1 hr
    omega
  · have h := budget.2 hr
    omega

theorem two_cut_short_path_capacity (ordinaryPairs shared : Nat)
    (pairBound : ordinaryPairs ≤ 6) (sharedBound : shared ≤ 4)
    (usedPairs : 8 ≤ ordinaryPairs + shared)
    (capacity : 2 * shared ≤ (8 - 2 * shared) + 4 * (ordinaryPairs + shared - 8)) :
    ordinaryPairs = 6 ∧ 2 ≤ shared := by
  omega

theorem rank_nine_reductions (degree complement rank vertices excess : Nat)
    (positive : 3 ≤ degree) (complementLower : 3 ≤ complement)
    (bound : degree + complement ≤ rank) (rankBound : rank ≤ 9)
    (rankFormula : vertices + excess + 2 = 2 * rank) :
    degree ≤ 6 ∧ vertices + excess ≤ 16 := by
  omega

theorem four_small_odd_components (t odd twoBorders degreeSum : Nat)
    (tutte : t + 2 ≤ odd) (cutLower : 4 * odd ≤ degreeSum + 2 * twoBorders)
    (cutUpper : degreeSum ≤ 4 * t) : 4 ≤ twoBorders := by
  omega

def insertEverywhere (x : Nat) : List Nat → List (List Nat)
  | [] => [[x]]
  | y :: ys => (x :: y :: ys) :: (insertEverywhere x ys).map (y :: ·)

def orders : List Nat → List (List Nat)
  | [] => [[]]
  | x :: xs => (orders xs).flatMap (insertEverywhere x)

private theorem remove_for_insertion {x : Nat} (order : List Nat) (member : x ∈ order) :
    ∃ rest, (x :: rest).Perm order ∧ order ∈ insertEverywhere x rest := by
  induction order with
  | nil => simp at member
  | cons y ys ih =>
    rcases List.mem_cons.mp member with h | h
    · subst y
      exact ⟨ys, List.Perm.refl _, by cases ys <;> simp [insertEverywhere]⟩
    · obtain ⟨rest, perm, ins⟩ := ih h
      refine ⟨y :: rest, (List.Perm.swap y x rest).trans (perm.cons y), ?_⟩
      simp [insertEverywhere, ins]

theorem mem_orders_of_perm {source order : List Nat} (perm : order.Perm source) :
    order ∈ orders source := by
  induction source generalizing order with
  | nil =>
    have eq : order = [] := List.Perm.eq_nil perm
    simp [orders, eq]
  | cons x xs ih =>
    have member : x ∈ order := perm.symm.mem_iff.mp (by simp)
    obtain ⟨rest, split, ins⟩ := remove_for_insertion order member
    have restPerm : rest.Perm xs := (split.trans perm).cons_inv
    exact List.mem_flatMap.mpr ⟨rest, ih restPerm, ins⟩

def subsetsOfSize : Nat → List Nat → List (List Nat)
  | 0, _ => [[]]
  | _ + 1, [] => []
  | k + 1, x :: xs =>
    (subsetsOfSize k xs).map (x :: ·) ++ subsetsOfSize (k + 1) xs

def oddSuccessiveGaps : List Nat → Bool
  | a :: b :: rest => (b - a) % 2 == 1 && oddSuccessiveGaps (b :: rest)
  | _ => true

def admitsDeletion (order selection : List Nat) : Bool :=
  let positions := order.zipIdx.filterMap fun (label, i) =>
    if selection.contains label then some i else none
  match positions with
  | [] => false
  | start :: rest =>
    oddSuccessiveGaps positions && (order.length + start - rest.getLastD start) % 2 == 1

def canSplitRings (second : List Nat) : Bool :=
  let first := List.range 9
  let fives := (subsetsOfSize 5 first).filter (admitsDeletion first)
  let threes := (subsetsOfSize 3 first).filter (admitsDeletion first)
  fives.any (admitsDeletion second) ||
    let common := threes.filter (admitsDeletion second)
    common.any fun a => common.any fun b => a.all fun i => !b.contains i

theorem nine_ring_certificate :
    ((orders [1, 2, 3, 4, 5, 6, 7, 8]).all fun order => canSplitRings (0 :: order)) = true := by
  native_decide

theorem every_second_ring (order : List Nat) (perm : order.Perm [1, 2, 3, 4, 5, 6, 7, 8]) :
    canSplitRings (0 :: order) = true :=
  List.all_eq_true.mp nine_ring_certificate order (mem_orders_of_perm perm)

end BergeFulkerson.Round3
