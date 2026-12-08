import Lean

namespace BergeFulkersonRound172

def edges : List (Nat × Nat) :=
  [(1,2),(1,3),(1,10),(2,4),(2,21),(3,6),(3,7),(4,5),(4,7),(5,6),(5,8),
   (6,17),(7,11),(8,13),(8,15),(9,10),(9,12),(9,15),(10,14),(11,12),(11,16),
   (12,13),(13,14),(14,22),(15,18),(16,19),(16,20),(17,18),(17,20),(18,19),
   (19,21),(20,22),(21,22)]

def vertices := (List.range 22).map (· + 1)

def other (v : Nat) (e : Nat × Nat) : Option Nat :=
  if v == e.1 then some e.2 else if v == e.2 then some e.1 else none

def enumerate : Nat → List Nat → List Nat
  | _, [] => [0]
  | 0, _ :: _ => []
  | k+1, v :: rest => edges.zipIdx.flatMap fun (e,i) =>
    match other v e with
    | some w =>
      if rest.contains w then
        (enumerate k (rest.filter (· != w))).map (· + 2^i)
      else []
    | none => []

def rows := (enumerate 11 vertices).mergeSort (· ≤ ·)

def reachable (graph : List (Nat × Nat)) (start : Nat) : Nat :=
  (List.range 21).foldl (fun reached _ =>
    graph.foldl (fun acc (u,v) =>
      if acc.testBit u || acc.testBit v then acc ||| (2^u) ||| (2^v) else acc) reached)
    (2^start)

def fullVertexMask : Nat := 2^23 - 2

def cutTriples : List (Nat × Nat × Nat) :=
  (List.range 33).flatMap fun i => (List.range 33).flatMap fun j =>
    ((List.range 33).filter fun k => i < j && j < k).map fun k => (i,j,k)

def leavesNoNontrivialShore (removed : Nat × Nat × Nat) : Bool :=
  let rest := (edges.zipIdx.filter fun (_,i) =>
    i != removed.1 && i != removed.2.1 && i != removed.2.2).map Prod.fst
  let reached := reachable rest 1
  let unseen := vertices.filter fun v => !reached.testBit v
  if reached == 2 then reachable rest 2 == fullVertexMask - 2
  else unseen.length ≤ 1

theorem strictCutsAndDegree :
    (cutTriples.all leavesNoNontrivialShore) = true ∧
    (vertices.all fun v => (edges.filter fun e => (other v e).isSome).length == 3) = true :=
  by native_decide

def exactCover (q : Nat) (indices : List Nat) : Bool :=
  (List.range 33).all fun e =>
    ((indices.map (rows[·]!)).filter (·.testBit e)).length == q

def quarterWitness : List Nat := [5,6,6,9,18,19,21,24,27,27,31,35]
def restrictedSupport : List Nat := [5,6,9,18,19,21,24,27,31,35]

def covers : List (List Nat) :=
  [[0,1,24,25,31,32],[2,9,18,23,27,34],[3,11,16,22,29,35],[4,7,19,25,26,30],
   [6,10,16,21,28,34],[8,13,17,20,27,32],[9,12,14,18,33,34],[5,9,15,25,27,30]]

theorem matchingWitnesses :
    rows.length = 36 ∧
    (rows.all fun a => rows.all fun b => a &&& b != 0) = true ∧
    exactCover 4 quarterWitness = true ∧
    (covers.all (exactCover 2)) = true ∧
    covers.flatten.eraseDups.length = 36 ∧
    exactCover 2 [0,6,18,24,31,35] = true :=
  by native_decide

def incidentRows (e : Nat) : List Nat :=
  restrictedSupport.filter fun i => rows[i]!.testBit e

theorem supportEquationData :
    ([13,1,3,9,15,7,0,19,5,2].map incidentRows) =
    [[6,27],[18,27,31],[27,31,35],[18,27,35],[6,9,18],[6,9,21],
     [6,9,24],[6,18,19],[5,9,19,24],[5,19,21,35]] :=
  by native_decide

theorem supportEquationsHaveNoIntegerSolution
    (z5 z6 z9 z18 z19 z21 z24 z27 z31 z35 : Int)
    (e13 : z6+z27=2) (e1 : z18+z27+z31=2) (e3 : z27+z31+z35=2)
    (e9 : z18+z27+z35=2) (e15 : z6+z9+z18=2) (e7 : z6+z9+z21=2)
    (e0 : z6+z9+z24=2) (e19 : z6+z18+z19=2) (e5 : z5+z9+z19+z24=2)
    (e2 : z5+z19+z21+z35=2) : False := by omega

def incidenceCount (e : Nat) : Nat := (rows.filter (·.testBit e)).length

def highIncidenceEdges :=
  (edges.zipIdx.filter fun (_,i) => incidenceCount i == 14).map Prod.fst

def lowerIncidenceEdges :=
  (edges.zipIdx.filter fun (_,i) => incidenceCount i != 14).map Prod.fst

def cutStats (inShore : Nat → Bool) : Nat × Nat :=
  let cut := edges.zipIdx.filter fun ((u,v),_) => inShore u != inShore v
  (cut.length, (cut.map fun (_,i) => incidenceCount i).sum)

theorem clearanceData :
    ((List.range 33).all fun e => 10 ≤ incidenceCount e && incidenceCount e ≤ 14 &&
      incidenceCount e % 2 == 0) = true ∧
    highIncidenceEdges.length = 6 ∧
    reachable lowerIncidenceEdges 1 = fullVertexMask ∧
    cutStats (· ≤ 7) = (5,68) :=
  by native_decide

theorem twiceClearsComponentDeterminant (d b : Int)
    (small : d = 1 ∨ d = -1 ∨ d = 2 ∨ d = -2) : ∃ z : Int, d*z=2*b := by
  rcases small with rfl | rfl | rfl | rfl
  · exact ⟨2*b, by omega⟩
  · exact ⟨-2*b, by omega⟩
  · exact ⟨b, rfl⟩
  · exact ⟨-b, by omega⟩

def ternaryRows : List Nat := [6,9,13,16,27,35,20,17,33]

def ternaryPositions (e : Nat) : List Nat :=
  (ternaryRows.zipIdx.filter fun (i,_) => rows[i]!.testBit e).map Prod.snd

def ternaryMinor : List (List Int) :=
  [0,1,2,3,5,7,9,13,16].map fun e => ternaryRows.map fun i =>
    if rows[i]!.testBit e then 1 else 0

def determinant : Nat → List (List Int) → Int
  | _, [] => 1
  | 0, _ :: _ => 0
  | k+1, row :: rest => (row.zipIdx.map fun (x,j) =>
    if x == 0 then 0 else
      (if j % 2 == 0 then x else -x) *
        determinant k (rest.map fun r => (r.take j) ++ (r.drop (j+1)))).sum

theorem ternaryVertexData :
    exactCover 3 ternaryRows = true ∧ determinant 9 ternaryMinor = 3 ∧
    [0,15,23,30].map ternaryPositions = List.replicate 4 [0,1,2] ∧
    ([1,6,5,23].map fun e => ((ternaryPositions e).filter (· < 3)).length) = [0,1,2,3] ∧
    exactCover 2 [6,9,16,20,28,35] = true ∧
    exactCover 2 [6,13,16,17,31,35] = true ∧
    exactCover 2 [9,13,14,16,33,35] = true :=
  by native_decide

def seamIntersectionProfile (v : Nat) : List Nat :=
  ((edges.zipIdx.filter fun (e,_) => (other v e).isSome).map fun (_,i) =>
    ((ternaryPositions i).filter (· < 3)).length).mergeSort (· ≤ ·)

theorem threePartitionTypes :
    [1,3,7].map seamIntersectionProfile = [[0,0,3],[0,1,2],[1,1,1]] :=
  by native_decide

end BergeFulkersonRound172
