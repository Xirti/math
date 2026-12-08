import Lean

namespace BergeFulkersonRound173

theorem capHalfInsertionOdd (w q : Nat)
    (wide : 5 ≤ w) (cross : q ≤ w) : 5 ≤ 2*w-q := by omega

theorem capHalfInsertionEven (w q : Nat)
    (wide : 6 ≤ w) (cross : q ≤ w)
    (evenWidth : w % 2 = 0) (oddCross : q % 2 = 1) : 7 ≤ 2*w-q := by omega

theorem twoRowsLeaveOneOnResidual {p m n : Nat}
    (mBit : m ≤ 1) (nBit : n ≤ 1)
    (positive : 0 < m+n → 1 ≤ p) (overlap : m+n=2 → 2 ≤ p) :
    m+n ≤ p := by omega

theorem forbiddenFractionalLoads (j : Nat)
    (atOverlap : j = 3+3) (atDisagreement : 2+2+3 ≤ j) : False := by omega

theorem safeJointInsertion (w r k q qNew : Nat)
    (strictWidth : r+2 ≤ w)
    (budget : q = k ∨ q+2 ≤ 2*(w-r)+k)
    (fewNew : qNew+k ≤ q+4) (oddCross : qNew % 2 = 1) :
    2*r-1 ≤ 2*w-qNew := by omega

def graph : List (Nat × Nat) :=
  [(1,2),(1,3),(1,4),(2,5),(2,6),(3,7),(3,8),(4,9),(4,10),
   (5,7),(5,9),(6,8),(6,11),(7,12),(8,13),(9,14),(10,11),(10,12),
   (11,15),(12,16),(13,17),(13,18),(14,19),(14,20),(15,16),(15,21),
   (16,22),(17,19),(17,21),(18,20),(18,22),(19,22),(20,21)]

def vertices := (List.range 22).map (· + 1)
def chosen : List Nat := [1,3,8,12,13,14,15,25,26,27,29]

def other (v : Nat) (e : Nat × Nat) : Option Nat :=
  if v == e.1 then some e.2 else if v == e.2 then some e.1 else none

def reachable (deleted : List Nat) (start : Nat) : Nat :=
  (List.range 21).foldl (fun seen _ =>
    (graph.zipIdx.filter fun (_,i) => !deleted.contains i).foldl
      (fun acc ((u,v),_) =>
        if acc.testBit u || acc.testBit v then acc ||| (2^u) ||| (2^v) else acc) seen)
    (2^start)

def smallCutTest : Bool :=
  let all := List.range 33
  all.all fun i => all.all fun j => all.all fun k =>
    if i < j && j < k then
      let seen := reachable [i,j,k] 1
      if seen == 2 then reachable [i,j,k] 2 == 2^23-4
      else (vertices.filter fun v => !seen.testBit v).length ≤ 1
    else true

def mask (ids : List Nat) : Nat := (ids.map (fun i => 2^i)).sum

def isMatching (m : Nat) : Bool :=
  vertices.all fun v =>
    (graph.zipIdx.filter fun (e,i) => m.testBit i && (other v e).isSome).length == 1

def doubleCover : List Nat :=
  [245442698,2427194657,642912961,5390804052,2953626386,5519888428]

theorem strictGraphAndDoubleCover :
    smallCutTest = true ∧
    (vertices.all fun v => (graph.filter fun e => (other v e).isSome).length == 3) = true ∧
    isMatching (mask chosen) = true ∧
    ((graph.zipIdx.filter fun ((u,v),_) => (u ≤ 9 : Bool) != (v ≤ 9 : Bool)).map Prod.snd)
      = [8,12,13,14,15] ∧
    (doubleCover.all isMatching) = true ∧
    ((List.range 33).all fun i => (doubleCover.filter (·.testBit i)).length == 2) = true :=
  by native_decide

def cap (v : Nat) : Nat := if v ≤ 9 then 0 else v
def cappedGraph := (graph.zipIdx.map fun ((u,v),i) => ((cap u, cap v),i)).filter fun (e,_) => e.1 != e.2

def enumerateRows (labelledEdges : List ((Nat × Nat) × Nat)) : Nat → List Nat → List (List Nat)
  | _, [] => [[]]
  | 0, _ :: _ => []
  | k+1, v :: rest => labelledEdges.flatMap fun (e,i) =>
    match other v e with
    | some w =>
      if rest.contains w then (enumerateRows labelledEdges k (rest.filter (· != w))).map (i :: ·)
      else []
    | none => []

def sortedCapRows :=
  (enumerateRows cappedGraph 7 (0 :: (List.range 13).map (·+10))).mergeSort fun a b =>
    a.head! < b.head! || (a.head! == b.head! && mask a ≤ mask b)

def capRowHits (i : Nat) := (sortedCapRows.zipIdx.filter fun (m,_) => m.contains i).map Prod.snd

theorem capEquations :
    [12,13,24,25,26,27,29,14].map capRowHits =
    [[2,3,4,5],[6,7,8,9],[4,5,8,9],[2,3,6,7,11,12],[2,3,6,7,10,13],
     [2,6,11,13],[3,7,10,12],[10,11]] := by native_decide

theorem tightCapCannotExtend
    (a b c d v w y z : Int)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (unused : a+b+c+d=0)
    (e25 : a+b+c+d+w+y=1) (e26 : a+b+c+d+v+z=1)
    (e27 : a+c+w+z=1) (e14 : v+w=1) : False := by omega

def poleEdges : List (Nat × Nat) :=
  [(1,2),(2,3),(3,4),(1,6),(2,7),(3,8),(4,9),(6,8),(7,9),(9,6)]

def poleVertices : List Nat := [1,2,3,4,6,7,8,9]

def coversPoleOnce (ids removed : List Nat) : Bool :=
  let selected := (poleEdges.zipIdx.filter fun (_,i) => ids.contains i).map Prod.fst
  poleVertices.all fun v =>
    (selected.filter fun e => (other v e).isSome).length == (if removed.contains v then 0 else 1)

theorem poleMatchingStates :
    coversPoleOnce [1,9] [1,4,7,8] = true ∧
    coversPoleOnce [0,2,7,8] [] = true ∧ coversPoleOnce [3,4,5,6] [] = true ∧
    ([1,9,0,2,7,8,3,4,5,6].mergeSort (· ≤ ·)) = List.range 10 :=
  by native_decide

def originalRows : List Nat := (enumerateRows graph.zipIdx 11 vertices).map mask

theorem allOriginalRowsIntersect :
    originalRows.length = 38 ∧
    (originalRows.all fun a => originalRows.all fun b => a &&& b != 0) = true :=
  by native_decide

def ternaryRows : List Nat :=
  [771813642,2427194657,2443257994,5390805130,1250448673,877020212,2719580756,5390865089,4498817620]

def seamDoubleCover : List Nat :=
  [245442698,877020212,2427194657,2719580756,5390865089,5519765770]

def hits (rows : List Nat) (edgeId : Nat) : List Nat :=
  (rows.zipIdx.filter fun (m,_) => m.testBit edgeId).map Prod.snd

def coversExactly (rows : List Nat) (q : Nat) : Bool :=
  rows.all isMatching && (List.range 33).all fun i => (hits rows i).length == q

theorem twoSeamStates :
    coversExactly ternaryRows 3 = true ∧ coversExactly seamDoubleCover 2 = true ∧
    ternaryRows.eraseDups.length = 9 ∧ ternaryRows.head! = mask chosen ∧
    [1,3,2,4].map (hits ternaryRows) = [[0,2,3],[0,2,3],[5,6,8],[5,6,8]] ∧
    [1,3,2,4].map (hits seamDoubleCover) = [[0,5],[0,5],[1,3],[1,3]] ∧
    ([1,3,2,4].map fun i => graph[i]!) = [(1,3),(2,5),(1,4),(2,6)] := by native_decide

theorem ternaryRankData :
    [1,0,7,20,11,2,5,16,27].map (hits ternaryRows) =
      [[0,2,3],[1,4,7],[2,3,7],[3,6,7],[1,2,3],[5,6,8],[1,4,5],[2,3,6],[0,4,8]] :=
  by native_decide

theorem ternaryRowsIndependent (a b c d e f g h i : Int)
    (e1 : a+c+d=0) (e0 : b+e+h=0) (e7 : c+d+h=0) (e20 : d+g+h=0)
    (e11 : b+c+d=0) (e2 : f+g+i=0) (e5 : b+e+f=0)
    (e16 : c+d+g=0) (e27 : a+e+i=0) :
    a=0 ∧ b=0 ∧ c=0 ∧ d=0 ∧ e=0 ∧ f=0 ∧ g=0 ∧ h=0 ∧ i=0 := by omega

theorem pairedPoleCoverage :
    coversPoleOnce [1,7,8] [1,4] = true ∧ coversPoleOnce [0,2,9] [7,8] = true ∧
    ([1,7,8,0,2,9].mergeSort (· ≤ ·)) = ([1,9,0,2,7,8].mergeSort (· ≤ ·)) :=
  by native_decide

def expandedGraph : List (Nat × Nat) :=
  let base := (graph.zipIdx.filter fun (_,i) => i != 0 && i != 16).map Prod.fst
  let enlarge v := if v ≤ 4 then v+26 else v+25
  base ++ [(1,23),(23,24),(24,2),(10,25),(25,26),(26,11)] ++
    poleEdges.map (fun (u,v) => (enlarge u,enlarge v)) ++
    [(23,27),(24,30),(25,32),(26,33)]

def expandedMatching : List Nat := [0,2,7,11,12,13,14,23,24,25,27,38,46,47,48,49,50]

def expandedDoubleCover : List (List Nat) :=
  [[0,2,6,10,12,19,21,23,24,25,34,36,38,44,45,47,48],
   [1,3,4,9,13,15,16,20,24,26,27,38,46,47,48,49,50],
   [4,7,9,10,16,17,19,21,26,29,31,33,37,39,46,49,50],
   [1,3,5,8,14,17,18,23,27,29,32,34,36,37,39,44,45],
   [5,6,8,11,15,18,20,22,28,30,31,33,35,40,41,42,43],
   [0,2,7,11,12,13,14,22,25,28,30,32,35,40,41,42,43]]

def expandedIsMatching (row : List Nat) : Bool :=
  (List.range 34).all fun v =>
    (expandedGraph.zipIdx.filter fun (e,i) => row.contains i && (other (v+1) e).isSome).length == 1

theorem expandedCoverCertificate :
    expandedGraph.length=51 ∧ expandedIsMatching expandedMatching = true ∧
    (expandedDoubleCover.all expandedIsMatching) = true ∧
    ((List.range 51).all fun i => (expandedDoubleCover.filter (·.contains i)).length == 2) = true :=
  by native_decide

def expandedCycles : List (List Nat) :=
  [[1,23,24,2,6,8,3,7,5,9,4],[10,25,26,11,15,16,12],[13,17,21,20,14,19,22,18],
   [27,28,32,34,30,29,33,31]]

def canon (e : Nat × Nat) : Nat × Nat := (min e.1 e.2, max e.1 e.2)

def circuitEdges (row : List Nat) := (row.zip (row.drop 1 ++ row.take 1)).map canon

theorem expandedCycleCertificate :
    expandedCycles.flatten.mergeSort (· ≤ ·) = (List.range 34).map (·+1) ∧
    let residual := expandedGraph.zipIdx.filter fun (_,i) => !expandedMatching.contains i
    let expected := expandedCycles.flatMap circuitEdges
    residual.length = expected.length ∧
    (residual.all fun (e,_) => expected.contains (canon e)) = true ∧
    (expected.all fun e => residual.any fun (f,_) => canon f == e) = true :=
  by native_decide

def expandedOddUnionWidths : List Nat :=
  (List.range 16).filterMap fun subset =>
    let shore := (expandedCycles.zipIdx.filter fun (_,i) => subset.testBit i).flatMap Prod.fst
    if shore.length % 2 == 1 then
      some (expandedGraph.filter fun (u,v) => shore.contains u != shore.contains v).length
    else none

theorem expandedMinimumFullOddCut :
    (expandedOddUnionWidths.all fun w => 7 ≤ w) = true ∧
    expandedOddUnionWidths.contains 7 = true :=
  by native_decide

end BergeFulkersonRound173
