import Lean

namespace BergeFulkerson.Round232

def grid : List Int := [-4,-3,-2,-1,0,1,2,3]

def orderedTuples : Nat → Int → List (List Int)
  | 0, _ => [[]]
  | k + 1, lo =>
    (grid.filter (fun x => lo ≤ x)).flatMap (fun x => (orderedTuples k x).map (x :: ·))

def pairBound : List Int → Bool
  | [] => true
  | x :: xs => xs.all (fun y => -2 ≤ x + y && x + y ≤ 4) && pairBound xs

def admissible (xs : List Int) : Bool :=
  xs.sum == 6 && xs.all (fun x => x % 2 == xs.headD 0 % 2) && pairBound xs

theorem allDoubledResidualPatterns :
    (orderedTuples 6 (-4)).filter admissible =
      [[-4,2,2,2,2,2],[-2,0,2,2,2,2],[-1,1,1,1,1,3],
       [0,0,0,2,2,2],[1,1,1,1,1,1]] := by
  native_decide

theorem residualCoordinateBounds (coord pairTotal : Int)
    (h : pairTotal = 4 * coord + 6)
    (hlo : -10 ≤ pairTotal) (hhi : pairTotal ≤ 20) :
    -4 ≤ coord ∧ coord ≤ 3 := by
  omega

def ps : List (Nat × Nat) :=
  [(0,1),(1,2),(2,3),(3,4),(4,0),(0,5),(1,6),(2,7),(3,8),(4,9),
   (5,7),(7,9),(9,6),(6,8),(8,5)]

def pRows : List (List Nat) :=
  [[0,2,9,10,13],[0,7,3,14,12],[4,1,8,10,12],
   [4,6,2,14,11],[5,1,3,13,11],[5,6,7,8,9]]

def cardMask (bound h : Nat) : Nat :=
  ((List.range bound).filter h.testBit).length

def crosses (shore : Nat) (edge : Nat × Nat) : Bool :=
  shore.testBit edge.1 != shore.testBit edge.2

theorem eachPetersenRowHasComplementFiveShore :
    (pRows.all fun row =>
      (List.range 1024).any fun s =>
        cardMask 10 s == 5 &&
          (List.range ps.length).all (fun i => row.contains i || !(crosses s ps[i]!))) = true := by
  native_decide

def c231 : List (Nat × List Nat) :=
  [(5,[3,5,9,48,80,54,106]),(5,[3,5,10,48,80,54,105]),
   (5,[3,5,10,48,80,54,108]),(5,[3,5,10,48,80,102,108]),
   (4,[3,5,24,96,43,51,78]),(4,[3,5,24,96,43,53,78]),
   (4,[3,5,24,96,43,54,86])]

def degree (rows : List Nat) (s : Nat) : Nat :=
  (rows.filter (fun row => row.testBit s)).length

def hasLeafNeighbour (unit heavy : List Nat) (s : Nat) : Bool :=
  (List.range 7).any fun t =>
    t != s && degree unit t == 1 && 1 ≤ degree heavy t &&
      unit.any (fun row => row.testBit s && row.testBit t)

theorem nonHeavySlotsHaveLeafNeighbour :
    (c231.all fun (m,rows) =>
      (List.range 7).all fun s =>
        degree (rows.drop m) s != 0 || hasLeafNeighbour (rows.take m) (rows.drop m) s) = true := by
  native_decide

theorem singleUnitCounts :
    (c231.map fun (m,rows) =>
      ((List.range 7).filter (fun s => degree (rows.take m) s == 1)).length) =
      [5,4,4,4,6,6,6] := by
  native_decide

theorem threePathsHaveRequiredOwners :
    ((c231.drop 1 |>.take 3).all fun (m,rows) =>
      (rows.drop m).all (fun row => row.testBit 5) &&
        degree (rows.drop m) 4 ≤ 1 &&
        (rows.take m).contains 48 && (rows.take m).contains 80) = true := by
  native_decide

theorem intersectionUnitParity (width heavy : Nat) (e : Bool)
    (hwidth : width = 2 + 1 + (if e then 1 else 0) + 2 * heavy)
    (heven : width % 2 = 0) : e = true := by
  cases e with
  | false => simp at hwidth; omega
  | true => rfl

end BergeFulkerson.Round232
