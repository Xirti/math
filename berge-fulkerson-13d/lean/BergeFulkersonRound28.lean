import Lean

namespace BergeFulkerson.Round28

theorem four_petersen_slots_cannot_use_ten_spokes (copies : Nat) :
    4 + 4 * copies ≠ 10 := by
  omega

private def graphEdges : List (Nat × Nat) :=
  [(0,1),(1,2),(2,3),(3,4),(4,5),(5,6),(6,7),(7,8),(8,9),(9,10),(10,11),(11,0),
   (0,18),(18,19),(19,4),(1,6),(2,14),(14,15),(15,12),(12,9),
   (3,13),(13,16),(16,17),(17,8),(5,10),(7,11),(12,13),(15,18),(16,14),(17,19)]

private def edgeAt (i : Nat) : Nat × Nat := graphEdges[i]?.getD (20,20)

private def edgeKey (e : Nat × Nat) : Nat :=
  20 * min e.1 e.2 + max e.1 e.2

private def verticesIn (labels : List Nat) : List Nat :=
  (labels.flatMap fun label => [(edgeAt label).1,(edgeAt label).2]).mergeSort

theorem original_simple_and_cubic :
    graphEdges.all (fun (u,v) => u < 20 && v < 20 && u != v) = true ∧
    (graphEdges.map edgeKey).Nodup ∧
    (List.range 20).all (fun v =>
      (graphEdges.filter (fun (u,w) => u == v || w == v)).length == 3) = true := by
  native_decide

private def inShore (shore : UInt32) (v : Nat) : Bool :=
  ((shore >>> v.toUInt32) &&& 1) != 0

private def enoughCrossings (shore : UInt32) (target count : Nat) :
    List (Nat × Nat) → Bool
  | [] => false
  | (u,v) :: rest =>
    if inShore shore u = inShore shore v then enoughCrossings shore target count rest
    else if count + 1 = target then true
    else enoughCrossings shore target (count + 1) rest

private def verifyShoreMasks (passes : UInt32 → Bool) : Nat → Bool
  | 0 => true
  | remaining + 1 =>
    if passes remaining.toUInt32 then verifyShoreMasks passes remaining else false

private def shoreSize (shore : UInt32) : Nat :=
  ((List.range 20).filter (inShore shore)).length

private def cyclicCutPasses (shore : UInt32) : Bool :=
  if enoughCrossings shore 5 0 graphEdges then true
  else shoreSize shore ≤ 2 || 18 ≤ shoreSize shore

set_option maxHeartbeats 0 in
theorem original_cyclic_cut_certificate :
    verifyShoreMasks cyclicCutPasses (2 ^ 19) = true := by
  native_decide

private def originalLabels : List Nat := List.range 30

private def shortCycle : List Nat := [13,17,22,27,28,29]

private def donorSlots : List (List Nat) :=
  [[0,2,4,6,8,10,27,28,29],[1,3,5,7,9,11,27,28,29],
   [0,2,4,6,8,10,13,17,22],[1,3,5,7,9,11,13,17,22]]

private def conflict : List Nat := [12,14,15,16,23,24,25]

private def closeVertices : List Nat :=
  (List.range 20).filter (fun x => x != 12 && x != 13)

private def conflictVertices : List Nat :=
  closeVertices.filter (fun x => !([3,9,15,16] : List Nat).contains x)

theorem genuine_four_empty_slots :
    verticesIn conflict = conflictVertices ∧
    donorSlots.all (fun slot => verticesIn slot == closeVertices) = true ∧
    originalLabels.all (fun label =>
      donorSlots.flatten.count label ==
        (if label < 12 || shortCycle.contains label then 2 else 0)) = true ∧
    originalLabels.all (fun label =>
      ((conflict ++ conflict) ++ donorSlots.flatten).count label ==
        (if label == 18 || label == 19 || label == 20 || label == 21 || label == 26
          then 0 else 2)) = true := by
  native_decide

private def badResidualLabels : List Nat :=
  List.range 12 ++ (List.range 14).flatMap (fun i => [i+12,i+12])

private def badResidualEdges : List (Nat × Nat) := badResidualLabels.map edgeAt

theorem bad_residual_is_from_a_valid_peel :
    originalLabels.all (fun label =>
      (badResidualLabels ++ (donorSlots.take 2).flatten ++ [26,26]).count label == 2)
      = true := by
  native_decide

private def badOddCutPasses (shore : UInt32) : Bool :=
  if enoughCrossings shore 4 0 badResidualEdges then true else shoreSize shore % 2 == 0

set_option maxHeartbeats 0 in
theorem bad_residual_four_graph_cut_certificate :
    verifyShoreMasks badOddCutPasses (2 ^ 19) = true := by
  native_decide

private def firstCap : List Nat := [2,14,15,12,9]
private def secondCap : List Nat := [3,13,16,17,8]
private def shortCap : List Nat := [0,18,19]
private def threeShores : List (List Nat) := [firstCap,secondCap,shortCap]

theorem tight_odd_shores :
    threeShores.flatten.Nodup ∧
    threeShores.all (fun shore => shore.length % 2 == 1 &&
      (badResidualEdges.filter (fun (u,v) => shore.contains u != shore.contains v)).length == 4)
        = true := by
  native_decide

private def quotientVertex (x : Nat) : Nat :=
  if firstCap.contains x then 12
  else if secondCap.contains x then 13
  else if shortCap.contains x then 0
  else x

private def quotientEdges : List (Nat × Nat) :=
  ((badResidualEdges.map fun (u,v) => (quotientVertex u, quotientVertex v)).filter
    (fun (u,v) => u != v))

private def petersenWithDoubledSpokes : List (Nat × Nat) :=
  [(0,1),(1,12),(12,10),(10,11),(11,0),(4,5),(5,6),(6,7),(7,13),(13,4),
    (0,4),(0,4),(1,6),(1,6),(12,13),(12,13),(10,5),(10,5),(11,7),(11,7)]

theorem tight_contractions_give_doubled_petersen :
    (quotientEdges.map edgeKey).mergeSort =
      (petersenWithDoubledSpokes.map edgeKey).mergeSort := by
  native_decide

private def alternateSixSlots : List (List Nat) :=
  [[8,12,14,15,16,18,20,22,24,25],
   [0,3,5,9,13,16,18,21,23,25],
   [2,4,7,10,12,15,17,19,21,29],
   [1,6,11,14,19,20,23,24,27,28],
   [0,2,4,6,8,10,27,28,29,26],
   [1,3,5,7,9,11,13,17,22,26]]

theorem alternate_peel_gives_exact_six_slots :
    alternateSixSlots.length = 6 ∧
    ((alternateSixSlots.drop 4).map (fun slot => slot.filter (· != 26))).all
      donorSlots.contains = true ∧
    alternateSixSlots.all (fun slot => verticesIn slot == List.range 20) = true ∧
    originalLabels.all (fun label => alternateSixSlots.flatten.count label == 2) = true := by
  native_decide

end BergeFulkerson.Round28
