import Lean

namespace BergeFulkersonRound161

def crossing (u v : Bool) : Int := if u == v then 0 else 1

def change (a b c d : Bool) : Int :=
  crossing a c + crossing b d - crossing a b - crossing c d

theorem fourCycleChanges (a b c d : Bool) :
    -2 ≤ change a b c d ∧ change a b c d ≤ 2 ∧
      (change a b c d < 0 → a ≠ b ∧ c ≠ d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem forestProtectsSplitCut (value minimum split losses result : Int)
    (slack : minimum + 2 * split ≤ value)
    (forest : losses < split) (effect : value - 2 * losses ≤ result) :
    minimum + 2 ≤ result := by omega

theorem redBridgeForcesSmallerShore (r q p w outside result : Nat)
    (tightCore : q + p = r + 2) (strictCut : r + 2 ≤ q + w)
    (balance : result + w + 2 * outside = r + p) :
    result ≤ r ∧ (0 < outside → result < r) := by omega

abbrev Edge := Nat × Nat

def edge (u v : Nat) : Edge := (min u v, max u v)

def edgesOfCycle (vertices : List Nat) : List Edge :=
  (vertices.zip (vertices.drop 1 ++ vertices.take 1)).map fun (u, v) => edge u v

def crosses (shore : Nat) (e : Edge) : Bool :=
  shore.testBit e.1 != shore.testBit e.2

def cutSize (shore : Nat) (edges : List Edge) : Nat :=
  (edges.filter (crosses shore)).length

def prismRails : List Edge :=
  edgesOfCycle [0,1,2,3,4,5,6] ++ edgesOfCycle [7,9,8,11,10,12,13]

def prismSpokes : List Edge := (List.range 7).map fun i => (i, i + 7)

def prismNewRed : List Edge :=
  ((prismRails ++ prismSpokes).filter fun e =>
    !([(0,7),(5,12),(1,2),(3,4),(8,9),(10,11)] : List Edge).contains e)
    ++ [(0,1),(2,3),(4,5),(7,9),(8,11),(10,12)]

theorem prismRedBridge :
    prismNewRed.filter (crosses 2419) = [(6,13)] := by native_decide

def pairConsecutive : List Nat → List Edge
  | u :: v :: rest => edge u v :: pairConsecutive rest
  | _ => []

def oddCycleMatching (start length missing : Nat) : List Edge :=
  pairConsecutive ((List.range (length - 1)).map fun i =>
    start + (missing + 1 + i) % length)

def shift (byAmount : Nat) (es : List Edge) : List Edge :=
  es.map fun (u, v) => (u + byAmount, v + byAmount)

def halfSupport : List Edge :=
  edgesOfCycle (List.range 9) ++ edgesOfCycle ((List.range 10).map (9 + ·))
    ++ [(10,18)] ++ ((List.range 7).map fun i => (i + 2, i + 11))

def joins : List Edge := [(0,19),(1,20),(9,28)]
def support : List Edge := halfSupport ++ shift 19 halfSupport ++ joins

def directHalf (d phase : Nat) : List Edge :=
  oddCycleMatching 0 9 d ++ pairConsecutive ((List.range 10).map fun i =>
    9 + (phase + i) % 10)

def outerHalf (i : Nat) : List Edge :=
  (i, 9 + i) :: (oddCycleMatching 0 9 i ++ oddCycleMatching 10 9 (i - 1))

def directRows : List (List Edge) :=
  (List.range 2).flatMap fun d => (List.range 2).flatMap fun p =>
    (List.range 2).map fun q => (d, d + 19) :: (directHalf d p ++ shift 19 (directHalf d q))

def outerRows : List (List Edge) :=
  (List.range 7).flatMap fun i => (List.range 7).map fun j =>
    (9,28) :: (outerHalf (i + 2) ++ shift 19 (outerHalf (j + 2)))

def rowT : List Edge :=
  let half : List Edge := [(2,3),(4,5),(6,7),(8,17),(10,18),(11,12),(13,14),(15,16)]
  half ++ shift 19 half ++ joins

def rowU : List Edge :=
  let half : List Edge := [(0,1),(5,6),(7,8),(2,11),(3,12),(4,13),(10,18),(14,15),(16,17)]
  (9,28) :: (half ++ shift 19 half)

def spineRows := directRows ++ outerRows
def witnessRows := spineRows ++ [rowT, rowU]

def degree (v : Nat) (es : List Edge) : Nat :=
  (es.filter fun (u,w) => u == v || w == v).length

theorem thirtyEightRowsValid :
    spineRows.length = 57 ∧
    ((List.range 38).all fun v => degree v support == 3) = true ∧
    (witnessRows.all fun row => row.all support.contains &&
      (List.range 38).all fun v => degree v row == 1) = true ∧
    (support.all fun e => spineRows.any fun row => row.contains e) = true := by native_decide

def compatible (used shore : Nat) : Bool :=
  witnessRows.all fun row =>
    (row.filter fun e => used.testBit e.1 && used.testBit e.2 && crosses shore e).length ≤ 1

def singletonOrComplement (shore : Nat) : Bool :=
  let n := ((List.range 38).filter shore.testBit).length
  n == 1 || n == 37

-- Keep just partial assignments with at most one determined crossing in every row.
def noNontrivialTightCompletion (used shore : Nat) : List Edge → Bool
  | [] => !compatible used shore || singletonOrComplement shore
  | (u,v) :: rest =>
    if compatible used shore then
      let pair := 2^u + 2^v
      noNontrivialTightCompletion (used + pair) shore rest &&
        noNontrivialTightCompletion (used + pair) (shore + pair) rest
    else true

def firstRow : List Edge := (0,19) :: (directHalf 0 0 ++ shift 19 (directHalf 0 0))

theorem thirtyEightTightCutCertificate :
    (firstRow.all fun (u,v) => noNontrivialTightCompletion
      (2^u + 2^v) (2^u) (firstRow.filter (· != (u,v)))) = true := by native_decide

def leftCore : Nat := 2^9 - 1

theorem thirtyEightCoreCut :
    cutSize leftCore support = 9 ∧
    (spineRows.all fun row => cutSize leftCore row == 1) = true ∧
    cutSize leftCore rowT = 3 ∧ cutSize leftCore rowU = 3 := by native_decide

def uses (rows : List (List Edge)) (e : Edge) : Nat :=
  (rows.filter fun row => row.contains e).length

theorem thirtyEightCoreCapacityBounds :
    ((edgesOfCycle (List.range 9)).all fun e => 25 ≤ uses spineRows e) = true ∧
    ((support.filter (crosses leftCore)).all fun e => 4 ≤ uses spineRows e) = true := by
  native_decide

def directTradeRed : List Edge :=
  (support.filter fun e => !([(0,19),(1,20)] : List Edge).contains e) ++ [(0,1),(19,20)]

theorem directTradeCutsRedSupport :
    directTradeRed.filter (crosses (2^19 - 1)) = [(9,28)] := by native_decide

def fourTradeRed : List Edge :=
  let removed : List Edge := [(5,14),(6,15),(7,16),(8,17)]
  let added : List Edge := [(5,6),(7,8),(14,15),(16,17)]
  (support.filter fun e => !(removed ++ shift 19 removed).contains e) ++ added ++ shift 19 added

def threeRows : List (List Edge) :=
  [(0,19) :: (directHalf 0 0 ++ shift 19 (directHalf 0 0)),
   (1,20) :: (directHalf 1 1 ++ shift 19 (directHalf 1 1)), rowU]

theorem fourTradeOneFactorizations :
    (threeRows.all witnessRows.contains) = true ∧
    ((support ++ fourTradeRed).all fun e =>
      (fourTradeRed.filter (· == e)).length == uses threeRows e) = true := by native_decide

end BergeFulkersonRound161
