import Lean

namespace BergeFulkerson.Round226

theorem peakBudget (peak a b c d e load : Int)
    (ha : peak + 1 + a ≤ 2) (hb : peak + 1 + b ≤ 2)
    (hc : peak + 1 + c ≤ 2) (hd : peak + 1 + d ≤ 2)
    (he : peak + 1 + e ≤ 2)
    (hsum : peak + 1 + a + b + c + d + e = 2 - 2 * load) :
    2 * peak - 2 ≤ load := by
  omega

theorem twicePeakBudget (m a b c d e load : Int)
    (ha : 2 * m + 1 + a ≤ 2) (hb : 2 * m + 1 + b ≤ 2)
    (hc : 2 * m + 1 + c ≤ 2) (hd : 2 * m + 1 + d ≤ 2)
    (he : 2 * m + 1 + e ≤ 2)
    (hsum : 2 * m + 1 + a + b + c + d + e = 2 - 2 * load) :
    4 * m - 2 ≤ load := by
  omega

theorem exteriorBudget (outside expansions : Nat)
    (hcount : 7 ≤ outside) (hbudget : outside + expansions = 7) :
    outside = 7 ∧ expansions = 0 := by
  omega

theorem twoJointDifferenceImpossible (units outside : Nat)
    (htypes : 8 ≤ units + outside) (hu : units ≤ 2) (hz : outside ≤ 4) :
    False := by
  omega

theorem defectDegrees (base deficits restored : Nat)
    (hbase : base = 3 - deficits) (hdefects : deficits ≤ 1) (hrestore : restored = deficits) :
    base + restored = 3 := by
  omega

def listsWithin : Nat → Nat → List (List Nat)
  | 0, _ => [[]]
  | count + 1, budget => (List.range (budget + 1)).flatMap fun first =>
      if first = 0 then [] else (listsWithin count (budget - first)).map (first :: ·)

def cornerBound (first second : Nat) : Nat :=
  if (first == 3 && second == 1) || (first == 1 && second == 3) then 1
  else (first * second + 1) / 2

def pathBound : List Nat → Nat
  | first :: second :: rest => cornerBound first second + pathBound (second :: rest)
  | _ => 0

def cycleBound (weights : List Nat) : Nat :=
  pathBound weights + cornerBound (weights.headD 0) (weights.getLastD 0)

theorem smallPathWeights :
    ((List.range 7).all fun offset =>
      (listsWithin (offset + 1) 7).all fun weights => pathBound weights < weights.sum) = true := by
  native_decide

theorem smallCycleWeights :
    ((List.range 3).all fun offset =>
      (listsWithin (offset + 5) 7).all fun weights =>
        cycleBound weights ≤ weights.sum &&
          (cycleBound weights < weights.sum || weights.all (· == 1))) = true := by
  native_decide

end BergeFulkerson.Round226
