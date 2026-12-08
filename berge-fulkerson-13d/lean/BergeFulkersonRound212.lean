import Lean

namespace BergeFulkerson.Round212

theorem terminalBlockBudget (motherRank quotientRank localRank blocks degree vertices excess : Nat)
    (hlocal : localRank + quotientRank ≤ motherRank)
    (hdegree : degree + 2 * blocks ≤ 3 + 2 * quotientRank)
    (hcount : vertices + excess = degree + 2 * localRank) :
    vertices + excess + 2 * blocks ≤ 2 * motherRank + 3 := by
  omega

theorem eightPointTerminalBound (vertices excess blocks : Nat)
    (hbudget : vertices + excess + 2 * blocks ≤ 23)
    (hblocks : 7 ≤ blocks) (heven : vertices % 2 = 0) :
    vertices ≤ 8 := by
  omega

theorem commonOfThreeGivesHeavyType (multiplicity : Nat) (hcount : 3 ≤ 2 * multiplicity) :
    2 ≤ multiplicity := by
  omega

theorem outerLegsHaveSameColor (firstParallel secondParallel left right : Nat)
    (hl : left < 3 ∧ left ≠ firstParallel ∧ left ≠ secondParallel)
    (hr : right < 3 ∧ right ≠ firstParallel ∧ right ≠ secondParallel)
    (hp : firstParallel < 3 ∧ secondParallel < 3 ∧ firstParallel ≠ secondParallel) :
    left = right := by
  omega

def useProfile (coordinates : Nat) : Nat :=
  (if coordinates.testBit 0 then 3 else 0) ^^^
  (if coordinates.testBit 1 then 12 else 0) ^^^
  (if coordinates.testBit 2 then 53 else 0)

def weight (vector : Nat) : Nat := ((List.range 6).filter vector.testBit).length

def fourthPair (vector : Nat) : Nat := (vector / 4) % 4

def fourthPairRankAtMostOne (first second third : Nat) : Bool :=
  let restrictions := [first, second, third].map fourthPair
  restrictions.all (fun a => restrictions.all (fun b => a == 0 || b == 0 || a == b))

def admissibleLowRankCut (a b : Nat) : Bool :=
  let first := useProfile a
  let second := useProfile b
  let third := first ^^^ second
  (weight first + weight second + weight third) % 4 == 0 &&
    fourthPairRankAtMostOne first second third

set_option maxRecDepth 4096 in
theorem lowRankCutsUseOnlyPairedSlots :
    (List.range 7).all (fun i => (List.range 7).all (fun j =>
      let a := i + 1
      let b := j + 1
      if a != b && admissibleLowRankCut a b then a < 4 && b < 4 else true)) = true := by
  decide

end BergeFulkerson.Round212
