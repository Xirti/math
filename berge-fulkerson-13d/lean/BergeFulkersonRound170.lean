import Lean

namespace BergeFulkersonRound170

abbrev Edge := Nat × Nat

def gate : List Edge :=
  [(0,3),(0,11),(0,13),(1,2),(1,7),(1,10),(2,12),(2,13),(3,9),(3,10),(4,6),
   (4,11),(4,12),(5,7),(5,9),(5,13),(6,8),(6,9),(7,11),(8,10),(8,12)]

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

def multisetChoices {α : Type} : Nat → List α → List (List α)
  | 0, _ => [[]]
  | k+1, options =>
    options.zipIdx.flatMap fun (item,j) =>
      (multisetChoices k (options.drop j)).map (item :: ·)

def interlace (e f : Edge) : Bool :=
  (e.1 < f.1 && f.1 < e.2 && e.2 < f.2) ||
  (f.1 < e.1 && e.1 < f.2 && f.2 < e.2)

def crossingCount (row : List Nat) : Nat :=
  let edges := row.filterMap (gate[·]?)
  (edges.zipIdx.map fun (e,i) => ((edges.drop (i+1)).filter (interlace e)).length).sum

def factorial : Nat → Nat
  | 0 => 1
  | k+1 => (k+1)*factorial k

def gateRows := enumerate gate 7 (List.range 14)

def gateCovers :=
  (multisetChoices 6 gateRows).filter fun rows =>
    (List.range gate.length).all fun e => (rows.filter (·.contains e)).length == 2

def orderingCount (rows : List (List Nat)) : Nat :=
  factorial rows.length /
    ((rows.eraseDups.map fun row => factorial (rows.filter (· == row)).length).foldl (· * ·) 1)

def fixedFirstCount (row : List Nat) : Nat :=
  (gateCovers.map fun rows => orderingCount rows * (rows.filter (· == row)).length / 6).sum

theorem gateCuts :
    ((List.range 14).all fun v => (gate.filter fun (u,w) => u == v || w == v).length == 3) =
      true ∧
    ((List.range 16384).all fun mask =>
      let size := ((List.range 14).filter mask.testBit).length
      let width := (gate.filter fun (u,v) => mask.testBit u != mask.testBit v).length
      if 2 ≤ size && size ≤ 12 then 4 ≤ width else true) = true := by native_decide

def gateFactorization : List (List Nat) :=
  [[0,3,12,15,17,18,19],[2,4,6,9,11,14,16],[1,5,7,8,10,13,20]]

theorem gateCoverageAndPort :
    gateRows.length = 15 ∧ gateCovers.length = 27 ∧
    (gateCovers.all fun rows => ((rows.map crossingCount).sum)%2 == 0) = true ∧
    ((gateRows.filter (·.contains 15)).map fixedFirstCount) = [1680,1260,1680] ∧
    (gateFactorization.all gateRows.contains) = true ∧
    gateFactorization.flatten.mergeSort (· ≤ ·) = List.range 21 := by native_decide

def colorSet (mask : Nat) : List Nat := (List.range 6).filter mask.testBit

def pairs : List Nat := (List.range 64).filter fun m => (colorSet m).length == 2

def states : List (Nat × Nat) := pairs.flatMap fun a => pairs.map fun b => (a,b)

def stateIndex (a b : Nat) : Nat := 64*a+b

def inversionsBetween (a b : Nat) : Nat :=
  ((colorSet a).map fun x => ((colorSet b).filter (· < x)).length).sum

def vertexInversions (a b c : Nat) : Nat :=
  inversionsBetween a b + inversionsBetween a c + inversionsBetween b c

def stepModSeven (input : Array Nat) (firstUsesRung : Option Bool := none) : Array Nat := Id.run do
  let mut output := Array.replicate 4096 0
  for (a,b) in states do
    let x := input[stateIndex a b]!
    if x != 0 then
      for c in pairs do
        if c &&& (a ||| b) == 0 && (firstUsesRung.isNone || firstUsesRung == some (c.testBit 0)) then
          let u := 63-(a ||| c)
          let v := 63-(b ||| c)
          let i := stateIndex u v
          let sign := if (vertexInversions a c u + vertexInversions b c v)%2 == 0 then 1 else 6
          output := output.set! i ((output[i]!+sign*x)%7)
  return output

def verifyInput (a b : Nat) : Bool :=
  let initial := (Array.replicate 4096 0).set! (stateIndex a b) 1
  let final := (List.range 6).foldl (fun x _ => stepModSeven x) initial
  states.all fun (u,v) =>
    final[stateIndex u v]! == (if a == u && b == v then 1 else 0)

theorem sixRungsAreIdentityModuloSeven :
    (states.all fun (a,b) => verifyInput a b) = true := by native_decide

def bothLanesOmitFirst : List (Nat × Nat) :=
  states.filter fun (a,b) => !a.testBit 0 && !b.testBit 0

def conditionedStep (usesRung : Bool) (input : Array Nat) : Array Nat :=
  stepModSeven input (some usesRung)

def conditionedSix (usesRung : Bool) (a b : Nat) : Array Nat :=
  let initial := (Array.replicate 4096 0).set! (stateIndex a b) 1
  (List.range 6).foldl (fun x _ => conditionedStep usesRung x) initial

theorem allRungsUsedTransfersIdentity :
    (bothLanesOmitFirst.all fun (a,b) =>
      let final := conditionedSix true a b
      states.all fun (u,v) =>
        final[stateIndex u v]! == (if a == u && b == v then 1 else 0)) = true := by native_decide

theorem pairedOmissionsCommuteWithUse :
    (bothLanesOmitFirst.all fun (a,b) =>
      let x := (Array.replicate 4096 0).set! (stateIndex a b) 1
      let use := conditionedStep true
      let skipRung := conditionedStep false
      use (skipRung (skipRung x)) == skipRung (skipRung (use x))) = true := by native_decide

theorem fullFirstObservationChangesTransfer :
    conditionedSix false 6 24 = Array.replicate 4096 0 ∧
    (((conditionedSix false 6 6).toList.sum) % 7) = 1 := by native_decide

theorem noTripleRelationResonance (p k m : Nat)
    (bound : k < p) (atLeastTwo : 2 ≤ m) (rootDegree : 3*m ≤ k) :
    0 < k-m+2 ∧ k-m+2 < p := by omega

end BergeFulkersonRound170
