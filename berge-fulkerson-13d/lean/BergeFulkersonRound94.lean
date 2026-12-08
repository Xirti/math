import Lean

namespace BergeFulkersonRound94

theorem handleOddCut (r arms : Nat)
    (degree : 2 ≤ r) (positive : 0 < arms) (even : arms % 2 = 0) :
    r ≤ r - 2 + arms := by
  omega

theorem noTopLayer (r bottom middle : Nat)
    (degree : 2 ≤ r) (nonempty : 0 < middle)
    (balance : 2 * bottom = (2 * r - 3) * middle) :
    2 * r - 1 ≤ bottom + middle := by
  have two : 2 ≤ middle := by
    by_cases one : middle = 1
    · rw [one, Nat.mul_one] at balance
      omega
    · omega
  have lower : (2 * r - 3) * 2 ≤ (2 * r - 3) * middle :=
    Nat.mul_le_mul_left (2 * r - 3) two
  omega

theorem withTopLayer (r bottom middle top : Nat)
    (degree : 2 ≤ r) (nonempty : 0 < top)
    (balance : (2 * r - 2) * top ≤ middle) :
    2 * r - 1 + bottom ≤ bottom + middle + top := by
  have lower : (2 * r - 2) * 1 ≤ (2 * r - 2) * top :=
    Nat.mul_le_mul_left (2 * r - 2) nonempty
  rw [Nat.mul_one] at lower
  omega

theorem minimumWithTopLayer (r bottom middle top : Nat)
    (degree : 2 ≤ r) (nonempty : 0 < top)
    (balance : (2 * r - 2) * top ≤ middle)
    (size : bottom + middle + top = 2 * r - 1) :
    bottom = 0 ∧ middle = 2 * r - 2 ∧ top = 1 := by
  have lower : (2 * r - 2) * 1 ≤ (2 * r - 2) * top :=
    Nat.mul_le_mul_left (2 * r - 2) nonempty
  rw [Nat.mul_one] at lower
  omega

theorem minimumWithoutTopLayer (r bottom middle : Nat)
    (degree : 2 ≤ r) (nonempty : 0 < middle)
    (balance : 2 * bottom = (2 * r - 3) * middle)
    (size : bottom + middle = 2 * r - 1) :
    bottom = 2 * r - 3 ∧ middle = 2 := by
  have two : 2 ≤ middle := by
    by_cases one : middle = 1
    · rw [one, Nat.mul_one] at balance
      omega
    · omega
  have lower : (2 * r - 3) * 2 ≤ (2 * r - 3) * middle :=
    Nat.mul_le_mul_left (2 * r - 3) two
  omega

private def leftPart := [0, 2, 4, 6, 9, 11, 13, 15]
private def rightPart := [1, 3, 5, 7, 8, 10, 12, 14]

private def mkEdges : List (Nat × Nat) :=
  (List.range 8).flatMap fun i =>
    [(i, (i + 1) % 8), (8 + i, 8 + (i + 3) % 8), (i, 8 + i)]

private def positiveCover : List (List Nat) :=
  [[0, 1, 2, 3, 6, 7, 4, 5], [4, 0, 6, 2, 7, 1, 5, 3], [3, 5, 1, 7, 0, 4, 2, 6]]

private def negativeCover : List (List Nat) :=
  [[0, 1, 2, 7, 6, 4, 5, 3], [4, 0, 6, 3, 7, 1, 2, 5], [3, 5, 1, 2, 0, 7, 4, 6]]

private def unorderedEdge (edge : Nat × Nat) : Nat × Nat :=
  (min edge.1 edge.2, max edge.1 edge.2)

private def exactOneCover (cover : List (List Nat)) : Bool :=
  let rows := cover.map fun row =>
    (leftPart.zip (row.map fun index => rightPart[index]!)).map unorderedEdge
  let used := rows.flatten
  cover.length == 3 &&
    cover.all (fun row => row.length == 8 &&
      (List.range 8).all (fun index => row.count index == 1)) &&
    used.length == 24 &&
    (mkEdges.map unorderedEdge).all (fun edge => used.count edge == 1)

private def inversionCount (row : List Nat) : Nat :=
  row.zipIdx.foldl (fun count (value, index) =>
    count + ((row.drop (index + 1)).filter fun suffixValue => suffixValue < value).length) 0

private def signParity (cover : List (List Nat)) : Nat :=
  (cover.map inversionCount).sum % 2

theorem mobiusKantorThreeRowTrade :
    exactOneCover positiveCover = true ∧ exactOneCover negativeCover = true ∧
    signParity (positiveCover ++ positiveCover) = 0 ∧
    signParity (positiveCover ++ negativeCover) = 1 := by
  native_decide

end BergeFulkersonRound94
