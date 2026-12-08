import Lean

namespace BergeFulkerson.Round31

theorem three_port_bounds (r a b c half internal : Int)
    (total : a + b + c = 2 * half) (internalNonnegative : 0 ≤ internal)
    (firstCut : r ≤ 2 * half + r - 2 * a)
    (secondCut : r ≤ 2 * half + r - 2 * b)
    (thirdCut : r ≤ 2 * half + r - 2 * c)
    (outsideCut : r ≤ 3 * r - (a + b + c) - 2 * internal) :
    0 ≤ half - a ∧ 0 ≤ half - b ∧ 0 ≤ half - c ∧ half ≤ r := by
  omega

theorem triangle_marginal_identities (a b c half : Int)
    (total : a + b + c = 2 * half) :
    (half - c) + (half - b) = a ∧
    (half - c) + (half - a) = b ∧
    (half - b) + (half - a) = c ∧
    (half - a) + (half - b) + (half - c) = half := by
  omega

theorem filler_degree_identities (r a b c half fillerAB fillerAC fillerBC : Int)
    (total : a + b + c = 2 * half)
    (fillerTotal : fillerAB + fillerAC + fillerBC = r - half) :
    let zA := fillerBC + half - a
    let zB := fillerAC + half - b
    let zC := fillerAB + half - c
    a + fillerAB + fillerAC + zA = r ∧
    b + fillerAB + fillerBC + zB = r ∧
    c + fillerAC + fillerBC + zC = r ∧ zA + zB + zC = r := by
  omega

theorem two_boundary_points_odd_shore
    (r half internal a b c crossedA crossedB crossedC fillerAB : Int)
    (total : a + b + c = 2 * half)
    (remainingOddCut : r ≤ internal + a + b + c - crossedA - crossedB - crossedC)
    (fillerBound : fillerAB ≤ r - half) (thirdCrossingNonnegative : 0 ≤ crossedC) :
    r ≤ internal + 2 * r - crossedA - crossedB + crossedC - 2 * fillerAB := by
  omega

theorem three_port_slots_unique
    (countAB countAC countBC otherAB otherAC otherBC : Int)
    (atA : countAB + countAC = otherAB + otherAC)
    (atB : countAB + countBC = otherAB + otherBC)
    (atC : countAC + countBC = otherAC + otherBC) :
    countAB = otherAB ∧ countAC = otherAC ∧ countBC = otherBC := by
  omega

theorem nonbipartite_star_order_bound
    (r leaves center bagBound order : Nat) (positive : 0 < r)
    (capacity : leaves * r ≤ center * r) (unequal : leaves ≠ center)
    (sizeBound : center ≤ bagBound) (orderEq : order = center + leaves)
    (evenOrder : order % 2 = 0) :
    order + 2 ≤ 2 * bagBound := by
  have bound : leaves ≤ center := Nat.le_of_mul_le_mul_right capacity positive
  omega

theorem petersen_slot_equations_force_even (coverMultiplicity allSpokes oneSpoke : Int)
    (spokeCount : allSpokes + oneSpoke = coverMultiplicity)
    (outerCount : 2 * oneSpoke = coverMultiplicity) :
    coverMultiplicity % 2 = 0 ∧ allSpokes = oneSpoke := by
  omega

private def edges : List (Nat × Nat) :=
  [(0,1),(0,2),(0,3),(1,4),(1,5),(2,4),(2,5),(3,4),(3,5)]

private def edgeAt (id : Nat) : Nat × Nat := edges[id]?.getD (6,6)

private def firstCover : List (List Nat) := [[1,3,8],[2,4,5],[0,6,7]]
private def secondCover : List (List Nat) := [[1,4,7],[2,3,6],[0,5,8]]

private def exactCover (slots : List (List Nat)) : Bool :=
  slots.all (fun slot =>
    (slot.flatMap (fun id => [(edgeAt id).1,(edgeAt id).2])).mergeSort == List.range 6) &&
  (List.range edges.length).all (fun id => slots.flatten.count id == 1)

private def crossingPorts (slot : List Nat) : List Nat :=
  ((slot.map edgeAt).filterMap fun (u,v) =>
    if u < 2 && 2 ≤ v then some v else none).mergeSort

theorem four_ports_can_have_two_distinct_pair_profiles :
    exactCover firstCover = true ∧ exactCover secondCover = true ∧
    firstCover.map crossingPorts = [[2,4],[3,5],[]] ∧
    secondCover.map crossingPorts = [[2,5],[3,4],[]] := by
  native_decide

private def petersenEdges : List (Nat × Nat) :=
  (List.range 5).map (fun i => (i,(i+1)%5)) ++
  (List.range 5).map (fun i => (i,5+i)) ++
  (List.range 5).map (fun i => (5+i,5+(i+2)%5))

private def petersenSlots : List (List Nat) :=
  [5,6,7,8,9] :: (List.range 5).map (fun i =>
    [5+i,(i+1)%5,(i+3)%5,10+(i+1)%5,10+(i+2)%5])

theorem petersen_base_has_exact_double_cover :
    petersenSlots.length = 6 ∧
    petersenSlots.all (fun slot =>
      (slot.flatMap (fun id =>
        let (a,b) := petersenEdges[id]?.getD (10,10)
        [a,b])).mergeSort == List.range 10) = true ∧
    (List.range petersenEdges.length).all (fun id => petersenSlots.flatten.count id == 2)
      = true := by
  native_decide

end BergeFulkerson.Round31
