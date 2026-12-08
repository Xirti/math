import Lean

namespace BergeFulkerson.Round27

theorem half_edge_label_equation (groupP groupQ inP inQ x : Bool) :
    let outP := Bool.xor inP x
    let outQ := Bool.xor inQ x
    (if groupP = groupQ then outP = outQ ∧ inP = inQ
      else outP = inQ ∧ inP = outQ) ↔
    Bool.xor (Bool.xor inP inQ) (Bool.xor groupP groupQ && x) = false := by
  cases groupP <;> cases groupQ <;> cases inP <;> cases inQ <;> cases x <;> decide

theorem one_of_three_linear_defects_is_zero (a b c : Bool)
    (relation : Bool.xor (Bool.xor a b) c = false) :
    a = false ∨ b = false ∨ c = false := by
  cases a <;> cases b <;> cases c <;> first | contradiction | decide

private def chords : List (Nat × Nat) :=
  [(0,3),(2,5),(4,7),(6,9),(8,11),(1,10)]

private def interlace (p q : Nat × Nat) : Bool :=
  (p.1 < q.1 && q.1 < p.2 && p.2 < q.2) ||
  (q.1 < p.1 && p.1 < q.2 && q.2 < p.2)

private def chordAdjacent (i j : Nat) : Bool :=
  interlace (chords[i]?.getD (0, 0)) (chords[j]?.getD (0, 0))

private def chordIndices : List Nat := List.range 6

theorem chord_graph_is_six_cycle :
    chordIndices.all (fun i => chordIndices.all (fun j =>
      chordAdjacent i j == ((i + 1) % 6 == j || (j + 1) % 6 == i))) = true := by
  native_decide

private def memberBit (mask : UInt32) (v : Nat) : Bool :=
  ((mask >>> v.toUInt32) &&& 1) != 0

private def degreeIn (mask : UInt32) (i : Nat) : Nat :=
  (chordIndices.filter (fun j => memberBit mask j && chordAdjacent i j)).length

private def laplacianWitness (mixed potential : UInt32) : Bool :=
  chordIndices.all fun i => !memberBit mixed i ||
    (degreeIn potential i + (if memberBit potential i then degreeIn mixed i else 0)) % 2 == 1

private def degreeWitness (unmixed : UInt32) : Bool :=
  chordIndices.all fun i => !memberBit unmixed i || degreeIn unmixed i % 2 == 1

private def supportsLaplacianWitness (mixed : UInt32) : Bool :=
  (List.range 64).any fun mask =>
    let potential := mask.toUInt32
    (potential &&& mixed) == potential && laplacianWitness mixed potential

theorem can_mix_complement_of_chords_one_and_two :
    degreeWitness 3 = true ∧ supportsLaplacianWitness 60 = true := by
  native_decide

theorem cannot_mix_all_four_port_chords :
    (List.range 64).any (fun mask =>
      let unmixed := mask.toUInt32
      (unmixed &&& 40) == unmixed &&
      degreeWitness unmixed &&
      supportsLaplacianWitness (63 ^^^ unmixed)) = false := by
  native_decide

private def graphEdges : List (Nat × Nat) :=
  [(0,1),(1,2),(2,3),(3,4),(4,5),(5,6),(6,7),(7,8),(8,9),(9,10),(10,11),(11,0),
    (0,12),(12,3),(2,14),(14,5),(4,13),(13,18),(18,19),(19,7),
    (6,16),(16,9),(8,15),(15,11),(1,17),(17,10),
    (12,20),(13,20),(14,21),(15,21),(20,21),(16,18),(19,17)]

private def edgeKey (e : Nat × Nat) : Nat :=
  22 * min e.1 e.2 + max e.1 e.2

theorem graph_is_simple_cubic :
    graphEdges.all (fun (u, v) => u < 22 && v < 22 && u != v) = true ∧
    (graphEdges.map edgeKey).Nodup ∧
    (List.range 22).all (fun v =>
      (graphEdges.filter (fun (a,b) => v == a || v == b)).length == 3) = true := by
  native_decide

private def reachesFive (shore : UInt32) (initial : Nat) : List (Nat × Nat) → Bool
  | [] => false
  | (u,v) :: rest =>
    if memberBit shore u = memberBit shore v then reachesFive shore initial rest
    else if initial = 4 then true else reachesFive shore (initial + 1) rest

private def shorePasses (shore : UInt32) : Bool :=
  if reachesFive shore 0 graphEdges then true
  else
    let size := ((List.range 22).filter (memberBit shore)).length
    size ≤ 2 || 20 ≤ size

private def checkShoreMasks : Nat → Bool
  | 0 => true
  | remaining + 1 =>
    if shorePasses remaining.toUInt32 then checkShoreMasks remaining else false

set_option maxHeartbeats 0 in
theorem twenty_two_vertex_small_cut_certificate :
    checkShoreMasks (2 ^ 21) = true := by
  native_decide

private def explicitCover : List (List Nat) :=
  [[0,2,5,7,9,16,23,26,28,31,32],
    [1,3,8,11,15,17,19,20,25,26,29],
    [1,3,6,8,10,12,15,27,29,31,32],
    [2,4,6,10,12,18,21,22,24,27,28],
    [0,5,7,13,14,16,18,21,23,25,30],
    [4,9,11,13,14,17,19,20,22,24,30]]

theorem twenty_two_vertex_exact_double_cover :
    explicitCover.length = 6 ∧
    explicitCover.all (fun matching =>
      (matching.flatMap (fun label =>
        let (u,v) := graphEdges[label]?.getD (22,22)
        [u,v])).mergeSort == List.range 22) = true ∧
    (List.range graphEdges.length).all (fun label =>
      explicitCover.flatten.count label == 2) = true := by
  native_decide

private def walkKeys : List Nat → List Nat
  | u :: v :: rest => edgeKey (u,v) :: walkKeys (v :: rest)
  | _ => []

private def circleKeys : List Nat → List Nat
  | [] => []
  | u :: rest => walkKeys (u :: (rest ++ [u]))

private def otherDonorFactor : List (List Nat) :=
  [[1,2,3,4,13,18,19,7,6,16,9,8,15,11,10,17],[0,12],[5,14]]

theorem peeled_pair_extends_to_four_empty_slots :
    let peeledLabels := ((explicitCover.drop 4).flatten).filter (· != 30)
    let peeledKeys := peeledLabels.map (fun label => edgeKey (graphEdges[label]?.getD (22,22)))
    let otherKeys := otherDonorFactor.flatMap circleKeys
    let used := peeledKeys ++ otherKeys
    otherDonorFactor.all (fun circuit => circuit.length % 2 == 0) = true ∧
    otherDonorFactor.flatten.mergeSort = List.range 20 ∧
    used.length = 40 ∧
    (List.range 26).all (fun label =>
      used.count (edgeKey (graphEdges[label]?.getD (22,22))) ==
        (if label < 12 then 1 else 2)) = true := by
  native_decide

end BergeFulkerson.Round27
