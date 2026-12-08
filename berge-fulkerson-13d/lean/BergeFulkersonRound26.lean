import Lean

namespace BergeFulkerson.Round26

inductive Pairing where
  | consecutive
  | crossing
  | wraparound
  deriving DecidableEq

private def partner (p : Pairing) (v : Fin 4) : Fin 4 :=
  match p with
  | .consecutive => if v = 0 then 1 else if v = 1 then 0 else if v = 2 then 3 else 2
  | .crossing => if v = 0 then 2 else if v = 1 then 3 else if v = 2 then 0 else 1
  | .wraparound => if v = 0 then 3 else if v = 1 then 2 else if v = 2 then 1 else 0

private def adjacentPairing (phase : Bool) : Pairing :=
  if phase then .consecutive else .wraparound

theorem distinct_pairings_have_no_common_pair (p q : Pairing) (different : p ≠ q)
    (v : Fin 4) : partner p v ≠ partner q v := by
  revert v
  cases p <;> cases q <;> first | contradiction | decide

theorem both_adjacent_pairings_change_crossing (phase : Bool) :
    adjacentPairing phase ≠ .crossing ∧ adjacentPairing (!phase) ≠ .crossing := by
  cases phase <;> decide

theorem exactly_one_adjacent_pairing_changes_noncrossing
    (p : Pairing) (phase : Bool) (notCrossing : p ≠ .crossing) :
    (adjacentPairing phase = p ∧ adjacentPairing (!phase) ≠ p) ∨
    (adjacentPairing phase ≠ p ∧ adjacentPairing (!phase) = p) := by
  cases p <;> cases phase <;> first | contradiction | decide

private def evenAfterJoining (reference routing : Pairing) (oddFirst oddSecond : Bool) :
    Bool :=
  if reference = routing then !oddFirst && !oddSecond else oddFirst == oddSecond

theorem two_odd_circuits_cancel_exactly_at_interlacing (reference : Pairing)
    (phase : Bool) :
    (evenAfterJoining reference (adjacentPairing phase) true true = true ∧
      evenAfterJoining reference (adjacentPairing (!phase)) true true = true) ↔
      reference = .crossing := by
  cases reference <;> cases phase <;> decide

theorem forest_component_branch_sum (weights : List Nat)
    (even : ∀ weight ∈ weights, weight % 2 = 0) : weights.sum % 2 = 0 := by
  induction weights with
  | nil => rfl
  | cons weight tail ih =>
    have headEven := even weight (by simp)
    have tailEven := ih (fun x hx => even x (by simp [hx]))
    simp only [List.sum_cons]
    omega

theorem forest_vertex_even_after_removing_even_branches
    (total weight : Nat) (branches : List Nat)
    (decomposition : total = weight + branches.sum) (totalEven : total % 2 = 0)
    (branchesEven : ∀ size ∈ branches, size % 2 = 0) : weight % 2 = 0 := by
  have sumEven := forest_component_branch_sum branches branchesEven
  omega

theorem even_cut_capacity_at_least_four (capacity certified : Nat)
    (even : capacity % 2 = 0) (lower : 3 ≤ certified) (domination : certified ≤ capacity) :
    4 ≤ capacity := by
  omega

private def edgeLabel (x y : Nat) : Nat :=
  24 * min x y + max x y

private def walkEdges : List Nat → List Nat
  | x :: y :: rest => edgeLabel x y :: walkEdges (y :: rest)
  | _ => []

private def circleEdges (vertices : List Nat) : List Nat :=
  match vertices with
  | [] => []
  | x :: _ => walkEdges (vertices ++ [x])

private def mixedPaths : List (List Nat) :=
  [[0,21,12,23,6],[2,13,8],[3,14,9],[5,15,11]]

private def otherPaths : List (List Nat) :=
  [[1,22,18,7],[4,19,20,10]]

private def firstFactor : List (List Nat) :=
  [[2,3,14,9,8,13],[5,6,23,12,21,0,11,15],[1,22],[18,7],[4,19],[20,10]]

private def secondFactor : List (List Nat) :=
  [[0,1,2,13,8,7,6,23,12,21],[3,4,5,15,11,10,9,14],[22,18],[19,20]]

private def portPaths : List (List Nat) :=
  [[12,21,0,11,15],[12,23,6,5,15],[13,2,3,14],[13,8,9,14]]

private def withinCapacity (used available : List Nat) : Bool :=
  used.all (fun e => used.count e ≤ available.count e)

private def cycleOfTwelve : List Nat :=
  circleEdges (List.range 12)

theorem twenty_four_vertex_even_factor_certificate :
    let vertices := (List.range 24).filter (fun x => x != 16 && x != 17)
    let paths := (mixedPaths ++ otherPaths).flatMap walkEdges
    let donorPool := cycleOfTwelve ++ paths ++ paths
    let factorEdges := (firstFactor ++ secondFactor).flatMap circleEdges
    (firstFactor ++ secondFactor).all (fun C => C.length % 2 == 0) = true ∧
    firstFactor.flatten.mergeSort = vertices ∧
    secondFactor.flatten.mergeSort = vertices ∧
    withinCapacity factorEdges donorPool = true ∧
    withinCapacity donorPool factorEdges = true := by
  native_decide

theorem twenty_four_vertex_four_port_routes :
    let available := cycleOfTwelve ++ mixedPaths.flatMap walkEdges
    portPaths.length = 4 ∧
    portPaths.all (fun P =>
      ([12,13] : List Nat).contains (P.headD 0) &&
      ([14,15] : List Nat).contains (P.getLastD 0)) = true ∧
    withinCapacity (portPaths.flatMap walkEdges) available = true := by
  native_decide

theorem twenty_four_vertex_mixed_edges_occur_once :
    let a := firstFactor.flatMap circleEdges
    let b := secondFactor.flatMap circleEdges
    (mixedPaths.flatMap walkEdges).all (fun e => a.count e == 1 && b.count e == 1) = true := by
  native_decide

end BergeFulkerson.Round26
