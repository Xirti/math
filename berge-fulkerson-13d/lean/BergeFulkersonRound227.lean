import Lean

namespace BergeFulkerson.Round227

theorem exteriorBudget (joints exterior : Nat)
    (hsize : 9 ≤ 1 + 2 * joints)
    (hneed : 2 * joints ≤ exterior) (hbudget : exterior ≤ 8) :
    joints = 4 ∧ exterior = 8 := by
  omega

theorem triangleBudget (joints exterior : Nat)
    (hsize : 9 ≤ 3 + 2 * joints)
    (hneed : 2 * joints ≤ exterior) (hbudget : exterior ≤ 6) :
    joints = 3 ∧ exterior = 6 := by
  omega

theorem nineCycleWeights (unit double : Nat)
    (htypes : unit + double = 9) (hdegree : 2 * (unit + 2 * double) + 11 = 5 * 9) :
    unit = 1 ∧ double = 8 := by
  omega

theorem evenCutAtLeastFour (width halfWidth : Nat)
    (heven : width = 2 * halfWidth) (hbound : 3 ≤ width) :
    4 ≤ width := by
  omega

theorem privatePeakBudget (m j a b c d e : Int)
    (ha : a ≤ -m - 1) (hb : b ≤ -m) (hc : c ≤ -m)
    (hd : d ≤ -m) (he : e ≤ -m)
    (hsum : m + a + b + c + d + e + 3 = 1 - j) :
    4 * m - 1 ≤ j := by
  omega

theorem bothExitCapsSaturated (heavy exterior usedU usedExterior : Nat)
    (hwidth : exterior + heavy = 4)
    (hU : usedU ≤ heavy + 1) (hE : usedExterior ≤ exterior)
    (hf : usedU + usedExterior = 5) :
    usedU = heavy + 1 ∧ usedExterior = exterior := by
  omega

def core : List (Nat × Nat) :=
  [(0,1),(1,2),(2,3),(3,4),(4,0),
   (5,7),(7,9),(9,6),(6,8),(8,5),
   (0,5),(1,6),(2,7),(3,8),(4,9)]

def high : List (Nat × Nat) := [(0,1),(2,3),(4,9),(6,8),(5,7)]

def inShore (mask vertex : Nat) : Bool := mask.testBit vertex

def crosses (mask : Nat) (edge : Nat × Nat) : Bool :=
  inShore mask edge.1 != inShore mask edge.2

def lowerCore : List (Nat × Nat) :=
  core.filter fun (a,b) =>
    a != 0 && b != 0 && (a,b) != (2,3) && (a,b) != (5,7)

def TMask : Nat := 1022

theorem lowerCoreCuts :
    ((List.range 511).drop 1 |>.all fun k =>
      let mask := 2 * k
      let count := (lowerCore.filter (crosses mask)).length
      count ≥ 1 && (count != 1 || mask == 32 || mask == TMask - 32)) = true := by
  native_decide

def nonports : List Nat := [2,3,6,7,8,9]

theorem inducedSixCycle :
    core.filter (fun (a,b) => nonports.contains a && nonports.contains b) =
      [(2,3),(7,9),(9,6),(6,8),(2,7),(3,8)] := by
  native_decide

theorem chosenRowAndDeficits :
    ((List.range 10).all fun v =>
      (high.filter (fun (a,b) => a == v || b == v)).length == 1) = true ∧
      high.contains (2,3) = true ∧ high.contains (6,8) = true := by
  native_decide

end BergeFulkerson.Round227
