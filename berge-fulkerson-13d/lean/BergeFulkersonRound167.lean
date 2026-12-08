import Lean

namespace BergeFulkersonRound167

theorem petersenSomeStateLegal (crossings nonedges : Nat)
    (sum : crossings = 10+2*nonedges) : 6 < crossings := by omega

theorem equalCorridorsGiveDescent (blocks rows oldOnce : Nat)
    (long : 2 ≤ blocks) (enoughRows : 3 ≤ rows)
    (leastRow : rows * oldOnce ≤ 15*(blocks+1)) :
    oldOnce < 10*blocks := by
  have bound : 3*oldOnce ≤ rows*oldOnce := Nat.mul_le_mul_right _ enoughRows
  omega

abbrev Edge := Nat × Nat

def edge (a b : Nat) : Edge := (min a b, max a b)

def petersen : List Edge :=
  (List.range 5).flatMap fun i => [(i,(i+1)%5),(5+i,5+(i+2)%5),(i,5+i)]

def capEdges (shift : Nat) : List Edge :=
  (petersen.filter fun e => e.1 != 0 && e.2 != 0).map fun (a,b) =>
    edge (a-1+shift) (b-1+shift)

def core : List Edge := capEdges 0 ++ capEdges 9 ++ [(0,9),(3,12),(4,13)]

def target : List Edge :=
  [(1,2),(3,8),(4,6),(5,7),(9,10),(11,16),(13,15),(14,17),(0,12)]

def cycleRow (cycle : List Nat) (parity : Nat) : List Edge :=
  let cycleEdges := cycle.zip (cycle.drop 1 ++ cycle.take 1)
  (cycleEdges.zipIdx.filter fun (_,i) => i%2 == parity).map fun ((u,v),_) => edge u v

def shortCycle : List Nat := [1,0,12,11]
def longCycle : List Nat := [1,6,8,5,0,9,14,16,13,4,7,2,3,12,17,15,10,11]
def commonComplement : List Edge := [(2,9),(3,10),(4,14),(5,13),(6,15),(7,16),(8,17)]

def otherRows : List (List Edge) :=
  [cycleRow shortCycle 0 ++ commonComplement, cycleRow shortCycle 1 ++ commonComplement,
   cycleRow longCycle 0, cycleRow longCycle 1]

def vertices := List.range 18

def perfect (row : List Edge) : Bool :=
  vertices.all fun v => (row.filter fun e => e.1 == v || e.2 == v).length == 1

def doubleEdges : List Edge := commonComplement ++ [(0,12),(1,11)]

theorem fourGraphPrefixData :
    ((target :: otherRows).all perfect) = true ∧
    perfect doubleEdges = true ∧
    (core.all fun e => ((target :: otherRows).filter (·.contains e)).length == 1) = true ∧
    (doubleEdges.all fun e => !core.contains e &&
      ((target :: otherRows).filter (·.contains e)).length == 2) = true ∧
    (target :: otherRows).flatten.all (fun e => core.contains e || doubleEdges.contains e) =
      true ∧
    (otherRows.filter fun row => !(row.any core.contains)).length = 1 := by
  native_decide

def mateAt (v : Nat) (e : Edge) : Option Nat :=
  if v == e.1 then some e.2 else if v == e.2 then some e.1 else none

def enumerate (graph : List Edge) : Nat → List Nat → List (List Nat)
  | _, [] => [[]]
  | 0, _ :: _ => []
  | fuel+1, v :: rest =>
    graph.zipIdx.flatMap fun (e,i) =>
      match mateAt v e with
      | none => []
      | some u =>
        if rest.contains u then
          (enumerate graph fuel (rest.filter (· != u))).map (i :: ·)
        else []

def reachable (order : Nat) (graph : List Edge) (start : Nat) : List Nat :=
  (List.range order).foldl (fun seen _ =>
    (seen ++ graph.flatMap (fun (a,b) =>
      (if seen.contains a then [b] else []) ++ (if seen.contains b then [a] else []))).eraseDups)
    [start]

def isBridge (order : Nat) (graph : List Edge) (candidate : Edge) : Bool :=
  graph.contains candidate &&
    !(reachable order (graph.erase candidate) candidate.1).contains candidate.2

def coreRows := enumerate core 9 vertices

theorem noLegalTargetReplacement :
    coreRows.length = 16 ∧
    (coreRows.all fun row =>
      let residual := (core.zipIdx.filter (fun (_,i) => !row.contains i)).map Prod.fst
      let afterReplacement := residual ++ target
      afterReplacement.any (isBridge 18 afterReplacement)) = true := by native_decide

def spliceSlots : List Nat := [3,4,0,1]

def usableSlot (copy slot : Nat) : Bool := slot != copy && slot != (copy+1)%5

theorem allRowSpliceSlots :
    (spliceSlots.zipIdx.all fun (slot,i) => usableSlot i slot && usableSlot (i+1) slot) =
      true ∧
    usableSlot 0 2 = true := by native_decide

structure Corridor where
  ends : Edge
  start : Nat
  firstColor : Nat
  lastColor : Nat

def corridors : List Corridor :=
  [⟨(4,6),18,0,0⟩,⟨(0,1),22,1,2⟩,⟨(0,5),24,2,2⟩,⟨(5,7),28,0,0⟩,
   ⟨(1,2),32,0,0⟩,⟨(1,6),36,1,1⟩,⟨(6,8),40,2,2⟩,⟨(2,3),44,2,2⟩,
   ⟨(2,7),48,1,1⟩,⟨(4,7),52,2,2⟩,⟨(3,8),56,0,0⟩,⟨(5,8),60,1,1⟩,
   ⟨(13,15),64,0,0⟩,⟨(9,10),68,0,0⟩,⟨(9,14),72,2,2⟩,⟨(14,16),76,1,1⟩,
   ⟨(10,11),80,1,1⟩,⟨(10,15),84,2,2⟩,⟨(15,17),88,1,1⟩,⟨(11,12),92,2,1⟩,
   ⟨(11,16),94,0,0⟩,⟨(13,16),98,2,2⟩,⟨(12,17),102,2,2⟩,⟨(14,17),106,0,0⟩,
   ⟨(0,9),110,0,1⟩,⟨(3,12),112,1,0⟩,⟨(4,13),114,1,1⟩]

def Corridor.isLong (c : Corridor) : Bool := c.firstColor == c.lastColor

def Corridor.singles (c : Corridor) : List (Edge × Nat) :=
  let a := c.start
  let z := if c.isLong then a+3 else a+1
  [(edge c.ends.1 a,c.firstColor),(edge z c.ends.2,c.lastColor)] ++
    (if c.isLong then [((a+1,a+2),if a == 114 then 2 else c.firstColor)] else [])

def Corridor.omitted (c : Corridor) : List Edge :=
  [(c.start,c.start+1)] ++ (if c.isLong then [(c.start+2,c.start+3)] else [])

def corridorSingles := corridors.flatMap Corridor.singles
def corridorOmitted := corridors.flatMap Corridor.omitted

def saturatedCubic : List (Edge × Nat) :=
  (corridors.flatMap fun c =>
    if c.isLong && c.start != 114 then
      [((c.start,c.start+2),c.firstColor),((c.start+1,c.start+3),c.firstColor)]
    else []) ++
  [((22,114),1),((23,115),2),((92,116),2),((93,117),1),((110,113),0),((111,112),1)]

def cubicMother := corridorSingles.map Prod.fst ++ corridorOmitted ++ saturatedCubic.map Prod.fst

def cubicRow (color : Nat) : List Edge :=
  ((corridorSingles.filter fun (_,j) => j == color).map Prod.fst) ++
    ((saturatedCubic.filter fun (_,j) => j != color).map Prod.fst)

def incidentCount (edges : List Edge) (v : Nat) : Nat :=
  (edges.filter fun (a,b) => a == v || b == v).length

theorem cubicPrefixData :
    (corridors.map Corridor.ends).length = 27 ∧
    ((corridors.map Corridor.ends).all core.contains) = true ∧
    cubicMother.length = cubicMother.eraseDups.length ∧
    (cubicMother.all fun (a,b) => a < b && b < 118) = true ∧
    ((List.range 118).all fun v => incidentCount cubicMother v == 3) = true ∧
    ((List.range 3).all fun i =>
      (List.range 118).all fun v => incidentCount (cubicRow i) v == 1) = true ∧
    corridorOmitted.length = 50 := by native_decide

def omittedColor (c : Corridor) : Nat :=
  if c.start == 114 then 0
  else if c.isLong then (c.firstColor+1)%3
  else 3-c.firstColor-c.lastColor

def coloredMother : List (Edge × Nat) :=
  corridorSingles ++
    (corridors.flatMap fun c => c.omitted.map fun e => (e,omittedColor c)) ++
    (corridors.flatMap fun c =>
      if c.isLong && c.start != 114 then
        [((c.start,c.start+2),(c.firstColor+2)%3),
         ((c.start+1,c.start+3),(c.firstColor+2)%3)]
      else []) ++
    [((22,114),2),((23,115),1),((92,116),1),((93,117),2),((110,113),1),((111,112),0)]

theorem cubicMotherIsOneFactorable :
    coloredMother.map Prod.fst = cubicMother ∧
    (coloredMother.all fun (_,i) => i < 3) = true ∧
    ((List.range 3).all fun i => (List.range 118).all fun v =>
      incidentCount ((coloredMother.filter fun (_,j) => j == i).map Prod.fst) v == 1) =
      true := by native_decide

def cubicCoreRows := enumerate (corridors.map Corridor.ends) 9 vertices

def cubicAfterReplacement (row : List Nat) : List Edge :=
  (corridors.zipIdx.flatMap fun (c,i) =>
    c.omitted ++ if row.contains i then c.omitted else c.singles.map Prod.fst) ++ cubicRow 0

def cubicBridgeCandidates : List Edge :=
  [(5,28),(4,18),(1,32),(3,56),(13,64),(14,106),(0,110)]

theorem cubicTargetCannotBeReplaced :
    cubicCoreRows.length = 16 ∧
    (cubicCoreRows.all fun row =>
      cubicBridgeCandidates.any (isBridge 118 (cubicAfterReplacement row))) = true := by
  native_decide

end BergeFulkersonRound167
