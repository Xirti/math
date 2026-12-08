import Lean

namespace BergeFulkersonRound184

theorem nonnegativeDegreeThreeCoordinates (a b c d e f : Int)
    (total : a + b + c + d + e + f = 3)
    (ab : 0 ≤ a + b) (ac : 0 ≤ a + c) (ad : 0 ≤ a + d)
    (ae : 0 ≤ a + e) (af : 0 ≤ a + f) : 0 ≤ a := by
  omega

theorem integralDifferenceCoordinateUpperBound (a b c d e f : Int)
    (total : a + b + c + d + e + f = 0)
    (ab : a + b ≤ 1) (ac : a + c ≤ 1) (ad : a + d ≤ 1)
    (ae : a + e ≤ 1) (af : a + f ≤ 1) : a ≤ 1 := by
  omega

theorem atMostOnePositiveUnit (a b : Int) (ab : a + b ≤ 1) :
    ¬ (a = 1 ∧ b = 1) := by
  omega

theorem doubledDifferenceCoordinateUpperBound (a b c d e f : Int)
    (total : a + b + c + d + e + f = 0)
    (ab : a + b ≤ 2) (ac : a + c ≤ 2) (ad : a + d ≤ 2)
    (ae : a + e ≤ 2) (af : a + f ≤ 2) : a ≤ 2 := by
  omega

theorem oddBoundedCoordinate (a : Int) (lo : -2 ≤ a) (hi : a ≤ 2)
    (odd : a % 2 = 1) : a = -1 ∨ a = 1 := by
  omega

theorem specialVerticesNeeded (order others special : Nat)
    (degreeTwoCount : others + 14 = order) (eightPorts : 8 ≤ others + 2 + special) :
    20 ≤ order + special := by
  omega

theorem noSparePortAtSixteen (otherMissing sixteenth : Nat)
    (totalMatchingEdges : 4 + otherMissing + sixteenth = 8)
    (firstThree : 3 ≤ otherMissing) : sixteenth ≤ 1 := by
  omega

private abbrev Edge := Nat × Nat

private def adjacent (edges : List Edge) (u v : Nat) : Bool :=
  edges.contains (u, v) || edges.contains (v, u)

private def core : List Nat := List.range 10
private def ring : List Nat := List.range 5
private def petersen : List Edge :=
  (ring.map fun i => (i, (i + 1) % 5)) ++
  (ring.map fun i => (i + 5, 5 + (i + 2) % 5)) ++
  (ring.map fun i => (i, i + 5))

private def matchings (edges : List Edge) : Nat → List Nat → List (List Edge)
  | _, [] => [[]]
  | 0, _ :: _ => []
  | fuel + 1, u :: rest =>
      (rest.filter (adjacent edges u)).flatMap fun v =>
        (matchings edges fuel (rest.filter (· != v))).map fun row => (u, v) :: row

private def nearRows (u v : Nat) : List (List Edge) :=
  matchings petersen 4 (core.filter fun w => w != u && w != v)

private def nearCertificate (u v : Nat) : Bool :=
  match nearRows u v with
  | [m, n] => (m.filter n.contains).length == if adjacent petersen u v then 0 else 1
  | _ => false

theorem petersenNearMatchingCertificates :
    core.all (fun u => core.all (fun v => u == v || nearCertificate u v)) = true := by
  native_decide

private def sixRows : List (List Edge) := matchings petersen 5 core

theorem petersenSixPerfectMatchings :
    sixRows.length = 6 ∧
      sixRows.all (fun m =>
        sixRows.all (fun n => m == n || (m.filter n.contains).length == 1)) = true := by
  native_decide

end BergeFulkersonRound184
