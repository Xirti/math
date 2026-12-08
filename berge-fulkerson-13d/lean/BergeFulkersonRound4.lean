import Lean

namespace BergeFulkerson.Round4

def doubledMidpoint (floor residue : Int) : Int :=
  2 * floor + if residue = 0 then 0 else 1

theorem midpoint_preserves_translation (floor residue shift : Int) :
    doubledMidpoint (floor + shift) residue =
      doubledMidpoint floor residue + 2 * shift := by
  unfold doubledMidpoint
  split <;> omega

theorem midpoint_preserves_reflection (floor residue denominator : Int)
    (residueSmall : residue < denominator) :
    doubledMidpoint (if residue = 0 then -floor else -floor - 1)
        (if residue = 0 then 0 else denominator - residue) =
      -doubledMidpoint floor residue := by
  by_cases zero : residue = 0
  · simp [doubledMidpoint, zero]
    omega
  · have other : denominator - residue ≠ 0 := by omega
    simp [doubledMidpoint, zero, other]
    omega

theorem midpoint_preserves_integer_box (floor residue lower upper : Int)
    (lo : lower ≤ floor) (hi : floor ≤ upper)
    (upperClosed : floor = upper → residue = 0) :
    2 * lower ≤ doubledMidpoint floor residue ∧
      doubledMidpoint floor residue ≤ 2 * upper := by
  unfold doubledMidpoint
  split <;> omega

theorem complementary_pair_counts (n01 n02 n03 n12 n13 n23 b0 b1 b2 b3 : Int)
    (h0 : n01 + n02 + n03 = b0) (h1 : n01 + n12 + n13 = b1)
    (h2 : n02 + n12 + n23 = b2) (h3 : n03 + n13 + n23 = b3) :
    2 * (n01 - n23) = b0 + b1 - b2 - b3 ∧
    2 * (n02 - n13) = b0 + b2 - b1 - b3 ∧
    2 * (n03 - n12) = b0 + b3 - b1 - b2 := by
  omega

theorem two_vertex_completion_cut (degree link remainder cut : Nat)
    (hlink : link + 2 = degree)
    (hrem : 0 < remainder) (heven : remainder % 2 = 0)
    (hcut : cut = link + remainder) : degree ≤ cut := by
  omega

theorem boundary_energy_decreases (larger smaller : Int) (gap : smaller + 4 ≤ larger) :
    (larger - 2) * (larger - 2) + (smaller + 2) * (smaller + 2) <
      larger * larger + smaller * smaller := by
  simp only [Int.mul_sub, Int.sub_mul, Int.mul_add, Int.add_mul]
  omega

def portTypes : List Nat := [0, 1, 2, 3]

def profileIndex (a b : Nat) : Nat :=
  let lo := min a b
  let hi := max a b
  match lo with
  | 0 => hi
  | 1 => 3 + hi
  | 2 => 5 + hi
  | _ => 9

def hasProfile (mask a b : Nat) : Bool :=
  mask.testBit (profileIndex a b)

def incidentProfiles (mask a : Nat) : List Nat :=
  portTypes.filter (hasProfile mask a)

def respectsKempe (mask : Nat) : Bool :=
  mask != 0 && portTypes.all fun a =>
    let row := incidentProfiles mask a
    (row.isEmpty || decide (2 ≤ row.length)) &&
      (!(row.length == 2 && hasProfile mask a a) ||
        row.all fun b => a == b || hasProfile mask b b)

def meetsAllClosures (mask : Nat) : Bool :=
  portTypes.all fun a => portTypes.all fun b =>
    a == b || hasProfile mask a a || hasProfile mask a b || hasProfile mask b b

def stateMasks : List Nat :=
  (List.range 1024).filter fun m => respectsKempe m && meetsAllClosures m

theorem four_port_profile_certificate :
    (stateMasks.all fun a => stateMasks.all fun b => (Nat.land a b) != 0) = true := by
  native_decide

end BergeFulkerson.Round4
