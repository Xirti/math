import Lean

namespace BergeFulkersonRound164

theorem midpointIsLegal (degree oldCap newCap middleCap : Nat)
    (oldBound : degree ≤ oldCap + 2) (newBound : degree ≤ newCap)
    (mean : oldCap + newCap = 2 * middleCap)
    (evenDegree : degree % 2 = 0) (evenCapacity : middleCap % 2 = 0) :
    degree ≤ middleCap := by omega

theorem atMostOneSplitBlock (k a b : Nat) (degree : 3 ≤ k)
    (left : 2*k-2 ≤ a) (right : 2*k-2 ≤ b) : 2*k < a+b := by omega

theorem internalBundleBudget (r b : Nat) (outerPositive : 1 ≤ b)
    (middlePositive : b < r) :
    2*r - 3 = (2*b - 1) + (2*(r-b) - 2) := by omega

theorem fourteenUncoveredSuffice (omitted firstWeight jointlyMissed : Nat)
    (few : omitted ≤ 14) (first : 3 * firstWeight ≤ omitted)
    (second : 5 * jointlyMissed ≤ firstWeight) : jointlyMissed = 0 := by omega

theorem swappingOppositeSegmentsFlipsBoth (left right a b : Nat)
    (opposite : a % 2 ≠ b % 2) :
    (left+a)%2 ≠ (left+b)%2 ∧ (right+b)%2 ≠ (right+a)%2 := by omega

def tripleTriangle : List (Nat × Nat) := [(0,1),(1,2),(0,2)]

def labelCovers (label : Nat) (e : Nat × Nat) : Bool :=
  label == e.1 || label == e.2

theorem twoRowsCoverTriangle :
    ((List.range 4).all fun a => (List.range 4).all fun b =>
      (tripleTriangle.all fun e => labelCovers a e || labelCovers b e) ==
      (a < 3 && b < 3 && a != b)) = true := by native_decide

theorem cyclicLiftColourConsistency :
    ((List.range 3).all fun i => (List.range 3).all fun a =>
      (List.range 3).all fun b =>
        let g := (a+3-b)%3
        ((i+g)%3+b)%3 == (i+a)%3) = true := by decide

abbrev Edge := Nat × Nat

def flower : List Edge :=
  ((List.range 5).flatMap fun i => [1,2,3].map fun j => (4*i,4*i+j))
    ++ ((List.range 4).flatMap fun i => [1,2,3].map fun j => (4*i+j,4*(i+1)+j))
    ++ [(17,1),(18,3),(19,2)]

def petersen : List Edge :=
  (List.range 5).flatMap fun i => [(i,(i+1)%5),(5+i,5+(i+2)%5),(i,5+i)]

def mateAt (v : Nat) (e : Edge) : Option Nat :=
  if v == e.1 then some e.2 else if v == e.2 then some e.1 else none

def enumerateRows (graph : List Edge) : Nat → List Nat → List (List Nat)
  | _, [] => [[]]
  | 0, _ :: _ => []
  | depth+1, v :: rest =>
    graph.zipIdx.flatMap fun (e,i) =>
      match mateAt v e with
      | none => []
      | some u =>
        if rest.contains u then
          (enumerateRows graph depth (rest.filter (· != u))).map (i :: ·)
        else []

def rowDegree (graph : List Edge) (row : List Nat) (v : Nat) : Nat :=
  (graph.zipIdx.filter fun (e,i) => row.contains i && (e.1 == v || e.2 == v)).length

def flowerCover : List (List Nat) :=
  [[1,3,6,9,14,17,19,23,25,27],
   [0,5,7,10,14,16,18,23,24,28],
   [1,5,8,10,12,15,19,21,26,28],
   [2,4,6,11,13,15,20,22,24,29]]

def duplicateRow : List Nat := [1,5,6,10,14,15,19,23,24,28]

theorem flowerRowsHaveExactCoverage :
    ([duplicateRow] ++ flowerCover).all (fun row =>
      (List.range 20).all fun v => rowDegree flower row v == 1) = true ∧
    ((List.range 30).all fun e =>
      (flowerCover.filter (·.contains e)).length == (if duplicateRow.contains e then 2 else 1)) =
      true := by native_decide

def flowerRows := enumerateRows flower 10 (List.range 20)

theorem flowerHasNoDisjointPair :
    flowerRows.length = 32 ∧
    (flowerRows.all fun a => flowerRows.all fun b => a.any b.contains) = true := by native_decide

def petersenRows := enumerateRows petersen 5 (List.range 10)

theorem petersenPairLabels :
    petersenRows.length = 6 ∧
    ((List.range 15).all fun e => (petersenRows.filter (·.contains e)).length == 2) = true ∧
    (petersenRows.all fun a => petersenRows.all fun b =>
      a == b || (a.filter b.contains).length == 1) = true := by native_decide

def stub (index side : Nat) : Nat := 10+2*index+side

def baseOuter : List (Edge × Nat) :=
  petersen.zipIdx.flatMap fun ((u,v),i) =>
    if i % 3 == 2 then [((u,stub i 0),3),((v,stub i 1),3)]
    else [((u,stub i 0),2),((v,stub i 1),1)]

def baseMiddle : List Edge :=
  (List.range 15).map fun i => (stub i 0,stub i 1)

def pairings : List (Edge × Nat) :=
  (List.range 5).flatMap fun i =>
    [((stub (3*i) 0,stub (3*i+1) 0),2),
     ((stub (3*i) 1,stub (3*i+1) 1),1),
     ((stub (3*i+2) 0,stub (3*((i+1)%5)+2) 1),3)]

def numberAt (es : List Edge) (v : Nat) : Nat :=
  (es.filter fun (a,b) => a == v || b == v).length

def fortyGraph : List Edge := baseOuter.map Prod.fst ++ baseMiddle ++ pairings.map Prod.fst

def fortyRow (c : Nat) : List Edge :=
  ((baseOuter.filter fun (_,p) => c == p).map Prod.fst)
    ++ ((pairings.filter fun (_,p) => c != p).map Prod.fst)

def labelCount (rows : List (List Edge)) (e : Edge) : Nat :=
  (rows.filter (·.contains e)).length

def palette := [1,2,3]

theorem fortyVertexPrefix :
    ((List.range 40).all fun v => numberAt fortyGraph v == 3) = true ∧
    ((palette.map fortyRow).all fun row =>
      row.all fortyGraph.contains && (List.range 40).all fun v => numberAt row v == 1) = true ∧
    ((fortyGraph.filter fun e => labelCount (palette.map fortyRow) e == 0) == baseMiddle) =
      true := by native_decide

def atBlock (block v : Nat) : Nat := 40+10*block+v

def ports (block : Nat) (old : Edge) : List Edge :=
  [(old.1,atBlock block 0),(old.2,atBlock block 5)]

def replacement (block : Nat) (old : Edge) : List Edge :=
  (petersen.zipIdx.filterMap fun ((u,v),i) =>
    if i == 2 then none else some (atBlock block u,atBlock block v)) ++ ports block old

def blockedMother : List Edge :=
  (baseOuter.map Prod.fst) ++ baseMiddle ++
    (pairings.zipIdx.flatMap fun ((old,_),i) => replacement i old)

def withPort : List (List Nat) := petersenRows.filter (·.contains 2)
def withoutPort : List (List Nat) := petersenRows.filter fun row => !row.contains 2

def chosen (c p : Nat) : List Nat :=
  if c == p then withoutPort.headD []
  else if c == (palette.filter (· != p)).headD 0 then withPort.headD []
  else (withPort.drop 1).headD []

def localRow (block : Nat) (old : Edge) (labels : List Nat) : List Edge :=
  petersen.zipIdx.flatMap fun ((u,v),i) =>
    if labels.contains i then
      if i == 2 then ports block old else [(atBlock block u,atBlock block v)]
    else []

def blockedRow (c : Nat) : List Edge :=
  ((baseOuter.filter fun (_,p) => c == p).map Prod.fst) ++
  (pairings.zipIdx.flatMap fun ((old,p),i) => localRow i old (chosen c p))

theorem oneHundredNinetyVertexPrefix :
    blockedMother.length = 285 ∧
    ((List.range 190).all fun v => numberAt blockedMother v == 3) = true ∧
    ((palette.map blockedRow).all fun row =>
      row.all blockedMother.contains && (List.range 190).all fun v => numberAt row v == 1) = true ∧
    (blockedMother.all fun e => labelCount (palette.map blockedRow) e ≤ 2) = true ∧
    (blockedMother.filter fun e => labelCount (palette.map blockedRow) e == 0).length = 60 := by
  native_decide

end BergeFulkersonRound164
