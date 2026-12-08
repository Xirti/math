import Lean

namespace BergeFulkerson.Round217

theorem middleRank (left right middle : Nat)
    (hbudget : left + right + middle = 12) :
    (left = 5 ∧ right = 5 → middle = 2) ∧
    (left + right = 9 → middle = 3) ∧
    (left = 4 ∧ right = 4 → middle = 4) := by
  omega

theorem smallThetaPaths (a b c : Nat) (hab : a ≤ b) (hbc : b ≤ c)
    (hcycle : 5 ≤ a + b) (htotal : a + b + c = 8) :
    a = 2 ∧ b = 3 ∧ c = 3 := by
  omega

theorem twoBranchCycleBound (a b : Nat)
    (hminimum : 2 ≤ a ∧ 2 ≤ b) (hbudget : a + b ≤ 4) :
    a = 2 ∧ b = 2 := by
  omega

theorem twoShoreNeighborsForceAnArmOfThree (a b : Nat)
    (ha : 2 ≤ a) (hb : 2 ≤ b) (htotal : a + b = 5) : a = 3 ∨ b = 3 := by
  omega

def petersenFirstTriple : List (List (Nat × Nat)) :=
  [[(0,1),(5,7),(6,8),(2,3),(4,9)],
   [(0,1),(2,7),(3,4),(5,8),(6,9)],
   [(0,5),(1,2),(6,8),(7,9),(3,4)]]

def petersenSecondTriple : List (List (Nat × Nat)) :=
  [[(0,5),(1,6),(2,7),(3,8),(4,9)],
   [(5,7),(1,2),(3,8),(0,4),(6,9)],
   [(1,6),(2,3),(7,9),(5,8),(0,4)]]

def petersenEdges : List (Nat × Nat) :=
  [(0,1),(1,2),(2,3),(3,4),(0,4),(5,7),(6,8),(7,9),(5,8),(6,9),
   (0,5),(1,6),(2,7),(3,8),(4,9)]

def oddSupport (edges : List (Nat × Nat)) (rows : List (List (Nat × Nat))) : List (Nat × Nat) :=
  edges.filter fun e => (rows.flatten.filter (· == e)).length % 2 == 1

def forkVertices (vertices : List Nat) (edges : List (Nat × Nat)) : List Nat :=
  vertices.filter fun v =>
    (edges.filter fun (a, b) => a == v || b == v).length == 3

theorem petersenTriplesGiveCommonStar :
    ((petersenFirstTriple ++ petersenSecondTriple).all (fun row =>
      (List.range 10).all fun v =>
        (row.filter fun (a, b) => a == v || b == v).length == 1)) = true ∧
    (petersenEdges.all (fun e =>
      ((petersenFirstTriple ++ petersenSecondTriple).flatten.filter (· == e)).length == 2)) = true ∧
    oddSupport petersenEdges petersenFirstTriple = oddSupport petersenEdges petersenSecondTriple ∧
    forkVertices (List.range 10) (oddSupport petersenEdges petersenFirstTriple) = [2, 5, 7, 9] ∧
    ((oddSupport petersenEdges petersenFirstTriple).filter fun (a, b) =>
      ([2, 5, 7, 9] : List Nat).contains a && ([2, 5, 7, 9] : List Nat).contains b) =
      [(5, 7), (7, 9), (2, 7)] := by
  decide

def trianglePort (neighbor : Nat) : Nat :=
  if neighbor == 2 then 10 else if neighbor == 5 then 11 else 12

def expandedEdge (u v : Nat) : Nat × Nat :=
  if u == 7 then (v, trianglePort v) else if v == 7 then (u, trianglePort u) else (u, v)

def expandRow (row : List (Nat × Nat)) : List (Nat × Nat) :=
  row.flatMap fun (u, v) =>
    let old := expandedEdge u v
    if u == 7 || v == 7 then
      let p := old.2
      let opposite := if p == 10 then (11, 12) else if p == 11 then (10, 12) else (10, 11)
      [old, opposite]
    else [old]

def expandedEdges : List (Nat × Nat) :=
  petersenEdges.map (fun (u, v) => expandedEdge u v) ++ [(10, 11), (10, 12), (11, 12)]

def expandedOddSupport : List (Nat × Nat) :=
  oddSupport expandedEdges (petersenFirstTriple.map expandRow)

theorem triangleExpansionGivesSixBranches :
    let first := petersenFirstTriple.map expandRow
    let second := petersenSecondTriple.map expandRow
    let vertices := (List.range 13).filter (· != 7)
    ((first ++ second).all (fun row => vertices.all fun v =>
      (row.filter fun (a, b) => a == v || b == v).length == 1)) = true ∧
    (expandedEdges.all (fun e =>
      ((first ++ second).flatten.filter (· == e)).length == 2)) = true ∧
    expandedOddSupport = oddSupport expandedEdges second ∧
    forkVertices vertices expandedOddSupport = [2, 5, 9, 10, 11, 12] ∧
    [(2, 10), (5, 11), (9, 12)].all expandedOddSupport.contains = true := by
  decide

end BergeFulkerson.Round217
