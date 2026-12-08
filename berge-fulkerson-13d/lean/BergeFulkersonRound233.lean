import Lean

namespace BergeFulkerson.Round233

theorem halfCutSlack (y a b value : Nat)
    (hy : 1 ≤ y) (hodd : y % 2 = 1) (hb : 1 ≤ b)
    (hw : 7 ≤ y + a + b) (hv : value = 2 * y + a + 2 * b) :
    9 ≤ value := by
  omega

theorem halfCutTight (y a b : Nat)
    (hy : 1 ≤ y) (hodd : y % 2 = 1) (hb : 1 ≤ b)
    (hw : 7 ≤ y + a + b) (hv : 2 * y + a + 2 * b = 9) :
    y = 1 ∧ a = 5 ∧ b = 1 := by
  omega

theorem rootCoordinateIntervalsDisjoint (beta : Int) (qa qb : Nat)
    (ha : qa ≤ 1) (hb : qb ≤ 1)
    (hup : 1 + (qa : Int) + beta = 5)
    (hdown : 1 + (qb : Int) + beta = 1) : False := by
  omega

theorem remainingOneTriplePair (blocks allUnit : Nat)
    (hb : 1 ≤ blocks) (hbudget : 2 * blocks + allUnit + 8 + 4 ≤ 14) :
    blocks = 1 ∧ allUnit = 0 := by
  omega

def bits (h : Nat) : Nat := ((List.range 7).filter h.testBit).length

def basicHalf : List Nat := [67,76,112]

def allowedOwner (row : Nat) : Bool :=
  (bits row == 2 || bits row == 4) &&
    basicHalf.all (fun h => bits (h &&& row) % 2 == 0)

theorem unitOwnerExactlyOnePair :
    ((List.range 128).filter (fun row => allowedOwner row && bits row == 2)) =
      [3,12,48] := by
  native_decide

def heavyOwners : List Nat :=
  (List.range 128).filter (fun row => allowedOwner row && bits row == 4)

theorem pairedHalfPatternsExcludeHeavyWitnessAwayFromCenter :
    (heavyOwners.all fun a =>
      heavyOwners.all fun b =>
        let common := a &&& b
        if bits common == 1 && common != 64 then
          basicHalf.any fun h =>
            (h &&& common) == 0 && bits (h &&& a) == 2 && bits (h &&& b) == 2
        else true) = true := by
  native_decide

end BergeFulkerson.Round233
