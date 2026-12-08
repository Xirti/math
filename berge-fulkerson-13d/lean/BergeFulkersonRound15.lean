import Lean

namespace BergeFulkerson.Round15

def evenDegreeRimWeight (half index : Nat) : Nat :=
  if index % 2 = 0 then half else half - 1

theorem ordinary_even_degree_port (half index : Nat) (positive : 1 ≤ half) :
    evenDegreeRimWeight half index + evenDegreeRimWeight half (index + 1) + 1 = 2 * half := by
  by_cases even : index % 2 = 0
  · have nextOdd : (index + 1) % 2 ≠ 0 := by omega
    simp only [evenDegreeRimWeight, even, nextOdd, if_true, if_false]
    omega
  · have nextEven : (index + 1) % 2 = 0 := by omega
    simp only [evenDegreeRimWeight, even, nextEven, if_true, if_false]
    omega

theorem even_degree_merged_port (half : Nat) (positive : 1 ≤ half) :
    evenDegreeRimWeight half 1 + evenDegreeRimWeight half (2 * half - 1) + 2 = 2 * half := by
  have lastOdd : (2 * half - 1) % 2 ≠ 0 := by omega
  simp only [evenDegreeRimWeight, lastOdd, if_false]
  change (half - 1) + (half - 1) + 2 = 2 * half
  omega

theorem odd_cycle_counts_unique (last : Nat) (evenLast : last % 2 = 0) (first second : Nat → Int)
    (step : ∀ i < last, first i + first (i + 1) = second i + second (i + 1))
    (closes : first last + first 0 = second last + second 0) :
    ∀ i ≤ last, first i = second i := by
  have forward : ∀ i ≤ last, first i - second i =
      (if i % 2 = 0 then first 0 - second 0 else second 0 - first 0) := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      intro within
      have inRange : i < last := by omega
      have previous := ih (by omega)
      have next := step i inRange
      by_cases even : i % 2 = 0
      · have nextOdd : (i + 1) % 2 ≠ 0 := by omega
        simp only [even, if_true] at previous
        simp only [Nat.succ_eq_add_one, nextOdd, if_false]
        omega
      · have nextEven : (i + 1) % 2 = 0 := by omega
        simp only [even, if_false] at previous
        simp only [Nat.succ_eq_add_one, nextEven, if_true]
        omega
  have atLast := forward last (Nat.le_refl last)
  simp only [evenLast, if_true] at atLast
  have sameStart : first 0 = second 0 := by omega
  intro i within
  have atI := forward i within
  simp [sameStart] at atI
  omega

theorem two_split_blocks_preserve_cut (oldBound degree firstPorts secondPorts firstCut secondCut : Nat)
    (firstPortBound : firstPorts ≤ degree) (secondPortBound : secondPorts ≤ degree)
    (firstIn : oldBound ≤ firstCut + firstPorts)
    (firstOut : oldBound ≤ firstCut + (degree - firstPorts))
    (secondIn : degree ≤ secondCut + secondPorts)
    (secondOut : degree ≤ secondCut + (degree - secondPorts)) :
    oldBound ≤ firstCut + secondCut := by
  omega

end BergeFulkerson.Round15
