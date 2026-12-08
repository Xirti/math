import Lean

namespace BergeFulkerson.Round25

theorem crossing_minimum_cut_counts (a b d a' b' : Nat)
    (first : b + d + a' = 4) (second : a + d + b' = 4)
    (lower : a + b + d = 4) (left : 2 ≤ a) (right : 2 ≤ b) :
    a = 2 ∧ b = 2 ∧ d = 0 ∧ a' = 2 ∧ b' = 2 := by
  omega

private def palettes : List (List Nat) :=
  [[0,1],[0,2],[0,3],[1,2],[1,3],[2,3]]

private def mixed (active palette : List Nat) : Bool :=
  (palette.filter active.contains).length == 1

private def swapColor (a b color : Nat) : Nat :=
  if color == a then b else if color == b then a else color

private def switchOtherGroup (fixed : Nat) (previous next : List Nat) : List Nat :=
  let other := (List.range 4).filter (fun color => previous.contains color != previous.contains fixed)
  match other with
  | [a,b] => next.map (swapColor a b)
  | _ => next

theorem transport_one_prescribed_color :
    palettes.all (fun active => active.all (fun fixed => palettes.all (fun previous =>
      !mixed active previous ||
        palettes.all (fun next =>
          mixed active next || mixed active (switchOtherGroup fixed previous next))))) = true := by
  native_decide

private def edges : List (Nat × Nat) :=
  (List.range 12).map (fun i => (i, (i + 1) % 12)) ++
    [(0,21),(21,12),(12,23),(23,6),(1,22),(22,18),(18,7),
     (2,13),(13,8),(3,14),(14,9),(4,19),(19,20),(20,10),(5,15),(15,11),
     (18,19),(20,21),(22,23),(16,12),(16,13),(17,14),(17,15),(16,17)]

private def originalCoreVertices : List Nat :=
  (List.range 24).filter (fun v => v != 16 && v != 17)

private def isPerfectMatching (vertices slot : List Nat) : Bool :=
  let used := slot.flatMap (fun e => match edges[e]? with
    | some (a,b) => [a,b]
    | none => [24,24])
  used.all vertices.contains && vertices.all (fun v => used.count v == 1)

private def donors : List (List Nat) :=
  [[0,3,7,10,13,15,17,19,22,24,26],[1,4,6,9,12,14,17,20,21,24,27],
   [2,11,13,15,16,18,20,22,23,25,26],[5,8,12,14,16,18,19,21,23,25,27]]

theorem original_donor_decomposition :
    donors.all (isPerfectMatching originalCoreVertices) = true ∧
    (List.range 28).all (fun e =>
      (donors.flatMap id).count e == (if e < 12 then 1 else 2)) = true := by
  native_decide

private def phaseClosed (parity : Nat) (shore : List Nat) : Bool :=
  ((edges.take 28).zipIdx.filter (fun (_, i) => 12 ≤ i || i % 2 == parity)).all
    (fun ((a,b),_) => shore.contains a == shore.contains b)

theorem two_phases_have_odd_closed_shores :
    phaseClosed 0 [0,1,22,18,7,6,23,12,21] = true ∧
    phaseClosed 1 [3,4,19,20,10,9,14] = true := by
  native_decide

private def repairs : List (List Nat) :=
  [[0,2,4,6,9,20,27,28,29,30,31,33],[1,4,7,9,11,13,15,17,21,24,32,34],
   [0,3,6,8,10,19,26,28,29,30,31,33],[1,3,5,7,10,12,14,17,22,24,32,34]]

private def completed : List (List Nat) :=
  repairs ++ (donors.drop 2).map (fun slot => slot ++ [35])

theorem four_slot_repair_certificate :
    completed.all (isPerfectMatching (List.range 24)) = true ∧
    (List.range 36).all (fun e => (completed.flatMap id).count e == 2) = true ∧
    (List.range 31).all (fun e =>
      (repairs.flatMap id).count e ==
        (if e < 12 then 1 else if 28 ≤ e then 2 else 0) +
          ((donors.take 2).flatMap id).count e) = true := by
  native_decide

end BergeFulkerson.Round25
