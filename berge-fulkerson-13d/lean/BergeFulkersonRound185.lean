import Lean

namespace BergeFulkersonRound185

theorem exceptionalDegreeFourProfile (a b c d e f : Int)
    (total : a + b + c + d + e + f = 4) (aNeg : a < 0)
    (ab : 0 ≤ a + b) (ac : 0 ≤ a + c) (ad : 0 ≤ a + d)
    (ae : 0 ≤ a + e) (af : 0 ≤ a + f) :
    a = -1 ∧ b = 1 ∧ c = 1 ∧ d = 1 ∧ e = 1 ∧ f = 1 := by
  omega

theorem eightDeletedEndpoints (order ordinaryDeleted specialDeleted : Nat)
    (total : ordinaryDeleted + specialDeleted + 1 = 8)
    (degreeTwoCount : ordinaryDeleted + 14 = order) :
    order + specialDeleted = 21 := by
  omega

theorem survivingDiamondNeedsTwentyVertices (order specialDeleted : Nat)
    (count : order + specialDeleted = 21)
    (atMostTwenty : order ≤ 20) (even : order % 2 = 0)
    (twoDistinctTerminals : specialDeleted + 2 ≤ 4) :
    order = 20 ∧ specialDeleted = 1 := by
  omega

theorem threeCrossingLabels (left right crossing : Nat)
    (leftBounds : 1 ≤ left ∧ left ≤ 2)
    (rightBounds : 1 ≤ right ∧ right ≤ 2)
    (odd : crossing % 2 = 1) (fourLabels : crossing ≤ 4)
    (evenCut : (left + right + crossing) % 2 = 0)
    (noSmallCut : 6 ≤ left + right + crossing) :
    left + right = 3 ∧ crossing = 3 := by
  omega

theorem specialStretchAlternatives (special : Nat)
    (availableInside : 3 ≤ 1 + 2 * special)
    (availableOutside : 3 + 1 + 2 * special ≤ 8) :
    special = 1 ∨ special = 2 := by
  omega

theorem threeLeafPortSigns (a b c : Int)
    (aUpper : a ≤ 1) (bUpper : b ≤ 1) (cUpper : c ≤ 1)
    (privateSum : 2 = -1 + a + b + c) :
    a = 1 ∧ b = 1 ∧ c = 1 := by
  omega

private abbrev Edge := Nat × Nat

-- 0 and 1 are the left and right diamond vertices.
-- 2 and 3 are its central vertices, and 4 and 5 are the exterior terminals.
private def diamond : List Edge :=
  [(0, 2), (0, 3), (1, 2), (1, 3), (2, 3), (0, 4), (1, 5)]

private def adjacent (edges : List Edge) (u v : Nat) : Bool :=
  edges.contains (u, v) || edges.contains (v, u)

private def matchable (edges : List Edge) : Nat → List Nat → Bool
  | _, [] => true
  | 0, _ :: _ => false
  | fuel + 1, u :: rest =>
      rest.any fun v =>
        adjacent edges u v && matchable edges fuel (rest.filter (· != v))

private def onePort (remaining : List Nat) (port : Nat) : Bool :=
  matchable diamond 3 (remaining ++ [port])

theorem deletedCenterAllowsBothPorts :
    onePort [0, 1, 3] 4 = true ∧ onePort [0, 1, 3] 5 = true := by
  native_decide

theorem deletedTerminalForcesOppositePort :
    onePort [1, 2, 3] 4 = false ∧ onePort [1, 2, 3] 5 = true ∧
      onePort [0, 2, 3] 4 = true ∧ onePort [0, 2, 3] 5 = false := by
  native_decide

theorem noSingletonDiamondCanSupportBothPorts :
    (List.range 4).all (fun u => !(onePort [u] 4 && onePort [u] 5)) = true := by
  native_decide

end BergeFulkersonRound185
