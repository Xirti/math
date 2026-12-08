import Lean

namespace BergeFulkersonRound159

/-- Coordinates are the doubled coefficients of three matching columns. -/
theorem sameParity (a b c : Nat) (ab : (a+b) % 2 = 0) (ac : (a+c) % 2 = 0) :
    a % 2 = b % 2 ∧ a % 2 = c % 2 := by
  omega

theorem unitPortForcesBothHalf (a b : Nat) (ha : a ≤ 1) (hb : b ≤ 1)
    (port : a+b = 2) : a = 1 ∧ b = 1 := by
  omega

theorem thirdCoefficientForced (a b c x y z : Int)
    (ab : a+b = x+y) (ac : a+c = x+z) (bc : b+c = y+z) : a = x ∧ b = y ∧ c = z := by
  omega

def alternates : List Bool → Bool
  | [a,b,c] => a != b && b != c
  | _ => false

/-- Positions in the tail follow an odd-length prefix. -/
def tailParities (order : List Nat) (selected : Nat) : List Bool :=
  ((order.zipIdx).filter fun (label,_) => selected.testBit label).map fun (_,i) => i % 2 == 0

def prefixPatterns : List (List Bool) :=
  [[],[true],[false],[true,true],[true,false],[false,true],[false,false]]

def commonTriple (prefixBits : List Bool) (selectedTail : Nat) : Bool :=
  alternates (prefixBits ++ tailParities [0,1,2,3] selectedTail) &&
    alternates (prefixBits ++ tailParities [1,2,3,0] selectedTail)

theorem commonTailTriplesUseRestrictedMasks :
    (prefixPatterns.all fun prefixBits => (List.range 16).all fun selectedTail =>
      selectedTail == 0 || !commonTriple prefixBits selectedTail ||
        [3,5,9,14].contains selectedTail) = true := by
  decide

theorem twoTailBlocksCannotCoverAllLabels :
    ([3,5,9,14].all fun a => [3,5,9,14].all fun b => a+b != 15) = true := by
  decide

theorem atMostFourLeavesLargeComplement (r picked : Nat) (large : 11 ≤ r)
    (small : picked ≤ 4) : (r+1)/2 < r-picked := by
  omega

theorem nearUniformRemainderCut (d oddPart other : Nat)
    (largeCut : 5 ≤ other) (residualParity : d % 2 ≤ oddPart) :
    3 * (d/2) + d ≤ other * (d/2) + oddPart := by
  have enough := Nat.mul_le_mul_right (d/2) largeCut
  omega

end BergeFulkersonRound159
