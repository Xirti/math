import Lean

namespace BergeFulkerson.Round23

theorem capacity_identity (common firstPhase secondPhase other : Nat) :
    (common + firstPhase) + (common + secondPhase) + (other + firstPhase) =
      2 * (common + firstPhase) + (other + secondPhase) := by
  omega

private def edges : List (Nat × Nat) :=
  (List.range 12).map (fun v => (v, (v + 1) % 12)) ++
    [(0,12),(12,6),(1,7),(2,13),(13,8),(3,14),(14,9),(4,10),(5,15),(15,11),
     (16,12),(16,13),(17,14),(17,15),(16,17)]

private def donors : List (List Nat) :=
  [[0,3,7,10,13,15,18,20],[1,4,6,9,12,16,17,21],
   [2,11,13,14,16,18,19,20],[5,8,12,14,15,17,19,21]]

private def repairs : List (List Nat) :=
  [[0,2,4,6,9,16,21,22,24],[1,4,7,9,11,13,17,23,25],
   [0,3,6,8,10,15,20,22,24],[1,3,5,7,10,12,18,23,25]]

private def isMatchingOn (order : Nat) (slot : List Nat) : Bool :=
  let vertices := slot.flatMap fun index =>
    match edges[index]? with
    | some (u,v) => [u,v]
    | none => [order,order]
  vertices.all (fun v => v < order) &&
    (List.range order).all (fun v => vertices.count v == 1)

theorem empty_slot_certificate :
    donors.all (isMatchingOn 16) = true ∧
    (List.range 22).all (fun e =>
      (donors.flatMap id).count e == (if e < 12 then 1 else 2)) = true := by
  native_decide

private def completed : List (List Nat) :=
  repairs ++ (donors.drop 2).map (fun slot => slot ++ [26])

theorem joint_repair_certificate :
    completed.all (isMatchingOn 18) = true ∧
    (List.range 27).all (fun e => (completed.flatMap id).count e == 2) = true ∧
    (List.range 22).all (fun e =>
      (repairs.flatMap id).count e ==
        (if e < 12 then 1 else 0) + ((donors.take 2).flatMap id).count e) = true := by
  native_decide

private def phaseClosed (parity : Nat) (shore : List Nat) : Bool :=
  ((edges.take 22).zipIdx.filter (fun (_, i) => 12 ≤ i || i % 2 == parity)).all
    (fun ((u,v), _) => shore.contains u == shore.contains v)

theorem both_phases_have_closed_odd_shores :
    phaseClosed 0 [0,1,7,6,12] = true ∧
    phaseClosed 1 [3,4,10,9,14] = true := by
  native_decide

private def shorePasses (mask : Nat) : Bool :=
  let size := ((List.range 18).filter (fun v => mask.testBit v)).length
  !(3 ≤ size && size ≤ 15) ||
    (5 ≤ (edges.filter (fun (u,v) => mask.testBit u != mask.testBit v)).length)

theorem example_has_no_small_cyclic_cut :
    (List.range (2 ^ 17)).all shorePasses = true := by
  native_decide

end BergeFulkerson.Round23
