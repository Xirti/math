import Lean

namespace BergeFulkersonRound158

abbrev Charge := Bool × Bool

def zero : Charge := (false, false)

def add (x y : Charge) : Charge := (x.1 != y.1, x.2 != y.2)

theorem addAssociative (x y z : Charge) : add (add x y) z = add x (add y z) := by
  obtain ⟨a,b⟩ := x
  obtain ⟨c,d⟩ := y
  obtain ⟨e,f⟩ := z
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> rfl

theorem cancelCharge (x p : Charge) : add x p = zero ↔ x = p := by
  obtain ⟨a,b⟩ := x
  obtain ⟨c,d⟩ := p
  cases a <;> cases b <;> cases c <;> cases d <;> decide

def walk (x : Charge) : List Charge → List Charge
  | [] => [x]
  | d :: ds => x :: walk (add x d) ds

theorem translateWalk (x y : Charge) (charges : List Charge) :
    walk (add x y) charges = (walk y charges).map (add x) := by
  induction charges generalizing y with
  | nil => rfl
  | cons d ds ih =>
    simp only [walk, List.map_cons, addAssociative, ih]

def groupColors : List Charge := [(false,false), (true,false), (false,true), (true,true)]

def coloredWalkPossible (charges : List Charge) : Bool :=
  groupColors.any fun initial => (walk initial charges).all fun x => x != zero

theorem fiveCycleOrderCanChangeFeasibility :
    let a : Charge := (true,false)
    let b : Charge := (false,true)
    let c := add a b
    coloredWalkPossible [b,a,c,a,a] = false ∧
    coloredWalkPossible [b,c,a,a,a] = true := by
  decide

abbrev Edge := Nat × Nat

def edge (a b : Nat) : Edge := (min a b, max a b)

def circuitEdges (vertices : List Nat) : List Edge :=
  (vertices.zip (vertices.drop 1 ++ vertices.take 1)).map fun (a,b) => edge a b

def peter : List Edge :=
  (List.range 5).flatMap fun i =>
    [edge i ((i+1)%5), edge (i+5) (((i+2)%5)+5), edge i (i+5)]

def symdiff (a b : List Edge) : List Edge :=
  a.filter (fun e => !b.contains e) ++ b.filter (fun e => !a.contains e)

def aRow := circuitEdges [0,4,9,6,1,2,7,5]
def bRow := circuitEdges [0,1,6,9,7,2,3,8,5]
def cRow := circuitEdges [0,4,9,7,5,8,3,2,1]

theorem PetersenSeamCertificate :
    (aRow ++ bRow ++ cRow).all peter.contains = true ∧
    (symdiff aRow bRow).all cRow.contains = true ∧
    cRow.all (symdiff aRow bRow).contains = true ∧
    aRow.length = 8 ∧ bRow.length = 9 ∧ cRow.length = 9 ∧
    aRow.contains (0,1) = false ∧
    bRow.contains (0,1) = true ∧ cRow.contains (0,1) = true ∧
    aRow.contains (1,2) = true ∧ bRow.contains (1,2) = false ∧
    aRow.contains (5,7) = true ∧ bRow.contains (5,7) = false := by
  decide

theorem joinedSupportBound (a b c support : Nat)
    (ha : a ≤ 8) (hb : b ≤ 9) (hc : c ≤ 9) (hs : 2*support = a+b+c) :
    support ≤ 13 := by omega

theorem linearGap (copies liftable attainable : Nat)
    (low : liftable = 24*copies) (high : 26*copies ≤ attainable) :
    2*copies ≤ attainable - liftable := by omega

/-! Finite certificate for the first graph in Brinkmann et al., Appendix 8.6. -/

def appendixEncoding : List Nat :=
  [9,11,17,6,10,25,8,12,31,8,9,16,21,26,27,16,27,11,23,33,23,10,12,14,18,
   19,24,29,22,34,16,17,29,20,22,32,20,26,30,22,31,24,34,26,28,28,33,30,32,32,34]

def vertices34 : List Nat := (List.range 34).map (· + 1)

def touches (v : Nat) (e : Edge) : Bool := e.1 == v || e.2 == v

def graph34 : List Edge :=
  (vertices34.foldl (fun (edges, data) u =>
    let missing := 3 - (edges.filter (touches u)).length
    (edges ++ (data.take missing).map (u, ·), data.drop missing)) ([], appendixEncoding)).1

def badFirst : Nat := 633753096624292
def badSecond : Nat := 366208660817994

def isMatching34 (mask : Nat) : Bool :=
  vertices34.all fun v =>
    ((graph34.zipIdx.filter fun (e,i) => touches v e && mask.testBit i).length == 1)

def capacity (i : Nat) : Nat :=
  2 - (if badFirst.testBit i then 1 else 0) - (if badSecond.testBit i then 1 else 0)

def residualEdges : List (Edge × Nat) :=
  graph34.zipIdx.filter fun (_,i) => capacity i > 0

def vertexComponents (edges : List Edge) : Nat → List Nat → List (List Nat)
  | 0, _ => []
  | _+1, [] => []
  | fuel+1, v :: remaining =>
      let connected := (List.range 34).foldl (fun reached _ =>
        edges.foldl (fun reached (u,w) =>
          if reached.contains u && !reached.contains w then w :: reached
          else if reached.contains w && !reached.contains u then u :: reached
          else reached) reached) [v]
      connected :: vertexComponents edges fuel (remaining.filter fun u => !connected.contains u)

def smallResidualDeletions : List (List Nat) :=
  let singleEdges := residualEdges.map Prod.snd
  let lightEdges := singleEdges.filter (fun i => capacity i == 1)
  [[]] ++ singleEdges.map (fun i => [i]) ++
    lightEdges.flatMap (fun i => (lightEdges.filter (· > i)).map fun j => [i,j])

theorem residualHasNoSmallOddCut :
    (smallResidualDeletions.all fun removed =>
      let left := (residualEdges.filter fun (_,i) => !removed.contains i).map Prod.fst
      (vertexComponents left 34 vertices34).all fun part => part.length % 2 == 0) = true := by
  native_decide

def enumerateMatchings : Nat → List Nat → List Nat
  | _, [] => [0]
  | 0, _ :: _ => []
  | fuel+1, v :: remaining =>
      residualEdges.flatMap fun ((u,w),i) =>
        if v == u && remaining.contains w then
          (enumerateMatchings fuel (remaining.erase w)).map (· + 5^i)
        else if v == w && remaining.contains u then
          (enumerateMatchings fuel (remaining.erase u)).map (· + 5^i)
        else []

def weightedTarget : Nat :=
  (List.range 51).foldl (fun acc i => acc + capacity i * 5^i) 0

theorem chosenPairHasNoResidualFactorization :
    let matchings := enumerateMatchings 17 vertices34
    let pairSums := matchings.flatMap fun a => matchings.map (a + ·)
    let pairs := pairSums.foldl (fun (seen : Std.HashSet Nat) weight => seen.insert weight) {}
    isMatching34 badFirst = true ∧ isMatching34 badSecond = true ∧ matchings.length = 62 ∧
      (pairSums.all fun weight => weight > weightedTarget || !pairs.contains (weightedTarget-weight)) = true := by
  native_decide

def cover34 : List Nat :=
  [1873655940520009,301963734958858,1287572441735825,638131630315618,361830125061268,40445754778916]

theorem originalGraphHasDoubleCover :
    graph34.length = 51 ∧ cover34.all isMatching34 = true ∧
      ((List.range 51).all fun i => (cover34.filter fun mask => mask.testBit i).length == 2) = true := by
  native_decide

def residualDoubleCover : List Nat :=
  [1312861213299465,1312861213299465,1426234160759441,1302476829795105,
   724038658368594,583706071319634,304651838235796,40445754778916]

theorem nonfactorableResidualHasDoubleCover :
    residualDoubleCover.length = 8 ∧ residualDoubleCover.all isMatching34 = true ∧
      ((List.range 51).all fun i =>
        (residualDoubleCover.filter fun mask => mask.testBit i).length == 2 * capacity i) = true := by
  native_decide

end BergeFulkersonRound158
