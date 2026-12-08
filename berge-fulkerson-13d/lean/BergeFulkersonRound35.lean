import Lean

namespace BergeFulkerson.Round35

theorem oddCutHeight
    (halfShore degree crossing inside : Int)
    (degreeSum : (2 * halfShore + 1) * degree = crossing + 2 * inside) :
    crossing - degree = 2 * (halfShore * degree - inside) := by
  rw [Int.add_mul, Int.one_mul, Int.mul_assoc] at degreeSum
  rw [Int.mul_sub]
  omega

theorem pairFunctionalConstant
    (positive negative first second parameter : Int) :
    negative * (first + parameter * positive) +
      positive * (second - parameter * negative) =
      negative * first + positive * second := by
  rw [Int.mul_add, Int.mul_sub]
  have sameProduct : negative * (parameter * positive) =
      positive * (parameter * negative) := by ac_rfl
  omega

theorem endpointUsesUnitHeight
    (height valueLeftFirst valueLeftSecond valueRightFirst valueRightSecond
      firstWeight secondWeight : Int)
    (leftZero : valueLeftFirst = 0) (rightZero : valueRightSecond = 0)
    (leftValue : height = firstWeight * valueLeftFirst + secondWeight * valueLeftSecond)
    (rightValue : height = firstWeight * valueRightFirst + secondWeight * valueRightSecond)
    (unit : firstWeight = 1 ∨ secondWeight = 1) :
    (firstWeight = 1 ∧ valueRightFirst = height) ∨
      (secondWeight = 1 ∧ valueLeftSecond = height) := by
  rcases unit with firstUnit | secondUnit
  · left
    exact ⟨firstUnit, by simpa [firstUnit, rightZero] using rightValue.symm⟩
  · right
    exact ⟨secondUnit, by simpa [secondUnit, leftZero] using leftValue.symm⟩

private def seedEdges : List (Nat × Nat) :=
  [(0, 2), (0, 3), (0, 7), (1, 4), (1, 5), (1, 6), (2, 3), (2, 4),
   (3, 6), (4, 5), (5, 7), (6, 7)]

private def countMatchings (edges : List (Nat × Nat)) : Nat → List Nat → Nat
  | _, [] => 1
  | 0, _ :: _ => 0
  | fuel + 1, v :: rest =>
    let neighbors := rest.filter fun w => edges.contains (min v w, max v w)
    neighbors.foldl (fun total w => total + countMatchings edges fuel (rest.erase w)) 0

theorem seedPortCounts :
    countMatchings seedEdges 8 [0, 1, 2, 3, 4, 5, 6, 7] = 5 ∧
    countMatchings seedEdges 6 [1, 3, 4, 5, 6, 7] = 1 ∧
    countMatchings seedEdges 6 [0, 1, 4, 5, 6, 7] = 1 ∧
    countMatchings seedEdges 6 [0, 1, 3, 5, 6, 7] = 3 ∧
    countMatchings seedEdges 4 [1, 5, 6, 7] = 2 := by
  decide

end BergeFulkerson.Round35
