import Lean

namespace BergeFulkerson.Round21

theorem even_occupancy_cut_parity (insideCore centers occupancy internal crossing : Nat)
    (evenOccupancy : occupancy % 2 = 0)
    (degreeSum : insideCore + centers * occupancy = 2 * internal + crossing) :
    crossing % 2 = insideCore % 2 := by
  have centerParity : (centers * occupancy) % 2 = 0 := by
    rw [Nat.mul_mod, evenOccupancy, Nat.mul_zero, Nat.zero_mod]
  omega

theorem one_port_cut_bound (first second : Nat) (oddFirst : first % 2 = 1)
    (oddSecond : second % 2 = 1) :
    4 ≤ 2 + first + second := by
  omega

theorem meredith_requires_even_multiplicity (copies allSpokes : Nat)
    (spokeCount : 4 * copies + 4 * allSpokes = 10 * copies) :
    copies % 2 = 0 := by
  omega

theorem active_capacity_lower_bound (active : Nat)
    (portsReassigned : 8 ≤ 2 * active) :
    4 ≤ active := by
  omega

private def cycleOf (vertices : List Nat) : List (Nat × Nat) :=
  vertices.zip (vertices.drop 1 ++ vertices.take 1)

private def oldChords : List (Nat × Nat) := [(1,8),(2,10),(3,7),(4,9)]

private def centerEdges : List (Nat × Nat) := [(12,0),(12,5),(13,6),(13,11),(12,13)]

private def baseEdges : List (Nat × Nat) := cycleOf (List.range 12) ++ oldChords ++ centerEdges

private def ladderEdges : List (Nat × Nat) :=
  cycleOf [0,1,2,3,4,5,15,17,6,7,8,9,10,11,16,14] ++
    oldChords ++ [(14,15),(16,17)] ++ centerEdges

private def isPerfectMatching (order : Nat) (edges : List (Nat × Nat)) (slot : List Nat) :
    Bool :=
  let vertices := slot.flatMap fun edge =>
    match edges[edge]? with
    | some (a,b) => [a,b]
    | none => [order,order]
  !vertices.contains order &&
    (List.range order).all (fun vertex => vertices.count vertex == 1)

private def baseSlots : List (List Nat) :=
  [[0,2,4,6,8,10,20],[1,3,7,9,11,17,18],[5,12,13,14,15,16,19]]

theorem base_one_factorization :
    baseSlots.all (isPerfectMatching 14 baseEdges) = true ∧
    (List.range 21).all (fun edge => (baseSlots.flatMap id).count edge == 1) = true := by
  native_decide

private def ladderSlots : List (List Nat) :=
  [[1,3,5,7,9,11,13,15,26],[1,4,6,10,12,14,18,22,24],[0,3,6,8,10,14,17,23,25],
   [5,7,13,15,16,17,18,19,26],[0,2,9,12,19,20,21,23,24],[2,4,8,11,16,20,21,22,25]]

theorem initial_ladder_cover :
    ladderSlots.all (isPerfectMatching 18 ladderEdges) = true ∧
    (List.range 27).all (fun edge => (ladderSlots.flatMap id).count edge == 2) = true ∧
    ladderSlots.head? = some (((List.range 16).filter (fun index => index % 2 == 1)) ++ [26]) := by
  native_decide

private def subsets : List Nat → List (List Nat)
  | [] => [[]]
  | v :: rest =>
      let shores := subsets rest
      shores ++ shores.map (v :: ·)

private def crosses (shore : List Nat) (edge : Nat × Nat) : Bool :=
  shore.contains edge.1 != shore.contains edge.2

theorem base_nontrivial_cuts :
    ((subsets (List.range 14)).filter (fun shore => 2 ≤ shore.length && shore.length ≤ 7)).all
      (fun shore => 4 ≤ (baseEdges.filter (crosses shore)).length) = true := by
  native_decide

end BergeFulkerson.Round21
