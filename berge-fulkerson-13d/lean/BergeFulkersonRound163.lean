import Lean

namespace BergeFulkersonRound163

theorem tightInterfaceSingle (r t used : Nat)
    (lower : t ≤ used) (upper : used + (2*r - t) ≤ 2*r) (ht : t ≤ 2*r) :
    used = t := by omega

theorem cycleExpansionForcesSingle (r mate capacity : Nat)
    (rLarge : 3 ≤ r) (capacityDef : capacity + mate + 1 = 2*r)
    (legal : 2*r - 2 ≤ capacity) (odd : mate % 2 = 1) : mate = 1 := by omega

theorem cubicBadCutMissesD (d e : Nat) (small : d + e < 2)
    (parity : e = 0 → d % 2 = 0) : d = 0 := by omega

inductive Entrance (Port : Type) where
  | first
  | second
  | other (label : Port)
  deriving DecidableEq

inductive AtTest (Port : Type) where
  | externalFirst
  | singleInternal
  | parallelInternal (edge : Port)
  deriving DecidableEq

inductive AtContinuation (Port : Type) where
  | fromOtherVertex
  | fromTestVertex
  | external (label : Port)

def testOutput (choice : Port) : Entrance Port → AtTest Port
  | .first => .externalFirst
  | .second => .singleInternal
  | .other _ => .parallelInternal choice

def continuation : Entrance Port → AtContinuation Port
  | .first => .fromOtherVertex
  | .second => .fromTestVertex
  | .other label => .external label

def recover : AtContinuation Port → Entrance Port
  | .fromOtherVertex => .first
  | .fromTestVertex => .second
  | .external label => .other label

theorem exactContinuation (input : Entrance Port) : recover (continuation input) = input := by
  cases input <;> rfl

theorem detectDesignatedPair (x y : Entrance Port) (a b : Port) :
    ((testOutput a x = .externalFirst ∧ testOutput b y = .singleInternal) ∨
     (testOutput a x = .singleInternal ∧ testOutput b y = .externalFirst)) ↔
    ((x = .first ∧ y = .second) ∨ (x = .second ∧ y = .first)) := by
  cases x <;> cases y <;> simp [testOutput]

theorem wholeChainForcesSame {Port : Type} (x y : Port)
    (excluded : ∀ i j : Port, i ≠ j → ¬ (x = i ∧ y = j)) : x = y := by
  by_cases h : x = y
  · exact h
  · exact False.elim (excluded x y h ⟨rfl, rfl⟩)

abbrev Edge := Nat × Nat

def edge (a b : Nat) : Edge := (min a b, max a b)

def rim (vs : List Nat) : List Edge :=
  (vs.zip (vs.drop 1 ++ vs.take 1)).map fun (u,v) => edge u v

def topCycle : List Nat := [0,1,2,10,11,12,20,21,22,4,3,14,13,24,23]

def bottom (block : Nat) : List Nat := (List.range 5).map fun j => 10*block + 5+j

def vertical (block position : Nat) : Edge :=
  (10*block + position, 10*block + 5 + position)

def blocks := List.range 3
def vertices := List.range 30
def spokes := blocks.flatMap fun i => (List.range 5).map (vertical i)

def graph : List Edge := rim topCycle ++ blocks.flatMap (rim ∘ bottom) ++ spokes

def localA (i : Nat) : List Edge := (List.range 5).map (vertical i)
def localB (i : Nat) : List Edge :=
  ([2,3,4].map (vertical i)) ++ [(10*i,10*i+1),(10*i+5,10*i+6)]
def localC (i : Nat) : List Edge :=
  [vertical i 0,(10*i+1,10*i+2),(10*i+3,10*i+4),(10*i+6,10*i+7),(10*i+8,10*i+9)]

def rowA := localA 0 ++ localC 1 ++ localB 2
def rowB := localB 0 ++ localA 1 ++ localC 2
def rowC := localC 0 ++ localB 1 ++ localA 2
def separateB := blocks.flatMap localB
def separateC := blocks.flatMap localC

def degree (es : List Edge) (v : Nat) : Nat :=
  (es.filter fun (a,b) => a == v || b == v).length

def isMatching (es : List Edge) : Bool :=
  es.all graph.contains && vertices.all fun v => degree es v == 1

theorem witnessRows :
    (vertices.all fun v => degree graph v == 3) = true ∧
    ([rowA,rowB,rowC,separateB,separateC].all isMatching) = true ∧
    (!(rowA.any fun e => rowB.contains e && rowC.contains e)) = true ∧
    (!(separateB.any separateC.contains)) = true := by native_decide

def cut (es : List Edge) (shore : List Nat) : Nat :=
  (es.filter fun (u,v) => shore.contains u != shore.contains v).length

theorem everyPairFails :
    (blocks.all fun i => cut graph (bottom i) == 5 && cut separateC (bottom i) == 1) = true ∧
    cut (rowA ++ rowB) (bottom 0) = 8 ∧ cut (rowB ++ rowC) (bottom 1) = 8 ∧
    cut (rowC ++ rowA) (bottom 2) = 8 := by native_decide

def topFromBottom (mask : Nat) : List Nat :=
  topCycle.filter fun v => mask.testBit (v/10)

def toggle (xs : List Nat) (v : Nat) : List Nat :=
  if xs.contains v then xs.filter (· != v) else v :: xs

theorem topCutUnderOneSpokeDisagreement :
    ((List.range 6).all fun i =>
      let selected := topFromBottom (i+1)
      4 ≤ cut (rim topCycle) selected &&
        topCycle.all (fun v => 4 ≤ cut (rim topCycle) (toggle selected v))) = true := by
  native_decide

def petersen : List Edge :=
  (List.range 5).flatMap fun i => [edge i ((i+1)%5), edge (i+5) (((i+2)%5)+5), (i,i+5)]

def half (layer index endNumber : Nat) : Nat := 20 + 30*layer + 2*index + endNumber

def firstLayer (layer index : Nat) : Nat := if index == 0 then 1-layer else layer

def outerEdges (layer index : Nat) (e : Edge) : List Edge :=
  [(10*firstLayer layer index + e.1, half layer index 0),
   (10*layer + e.2, half layer index 1)]

def outer : List Edge :=
  [0,1].flatMap fun layer => petersen.zipIdx.flatMap fun (e,i) => outerEdges layer i e

def middle : List Edge :=
  [0,1].flatMap fun layer => (List.range 15).map fun i => (half layer i 0, half layer i 1)

def twins : List Edge :=
  (List.range 30).map fun i => (20+i, 50+i)

def mother := outer ++ middle ++ twins
def cubicRemainder := outer ++ middle ++ middle

def outerColor (e : Edge) : Nat :=
  let originalVertex := e.1 % 10
  let port := ((e.2 - 20) % 30) / 2
  ((petersen.take port).filter fun f => f.1 == originalVertex || f.2 == originalVertex).length

def chosenOuter (color : Nat) : List Edge := outer.filter fun e => outerColor e == color

def cubicPrefixRow (color : Nat) : List Edge :=
  let taken := chosenOuter color
  taken ++ (twins.filter fun (v,_) => !(taken.any fun (_,p) => p == v))

def equalMultiplicities (xs ys : List Edge) : Bool :=
  (xs ++ ys).all fun e => (xs.filter (· == e)).length == (ys.filter (· == e)).length

theorem cubicRemainderWitness :
    ((List.range 80).all fun v => degree mother v == 3 && degree cubicRemainder v == 3) = true ∧
    ((List.range 3).all fun c =>
      (List.range 80).all fun v => degree (cubicPrefixRow c) v == 1) = true ∧
    equalMultiplicities (mother ++ mother)
      (cubicRemainder ++ ((List.range 3).flatMap cubicPrefixRow)) = true := by native_decide

end BergeFulkersonRound163
