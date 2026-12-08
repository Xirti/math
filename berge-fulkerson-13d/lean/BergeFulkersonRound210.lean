import Lean

namespace BergeFulkerson.Round210

theorem twoLocalPhases (a b c : Nat)
    (ha : a < 3 ∧ a ≠ 0) (hb : b < 3 ∧ b ≠ 1) (hc : c < 3 ∧ c ≠ 2)
    (distinct : a ≠ b ∧ b ≠ c ∧ c ≠ a) :
    (a = 1 ∧ b = 2 ∧ c = 0) ∨ (a = 2 ∧ b = 0 ∧ c = 1) := by
  omega

def walkEnd {V : Type} : V → List V → V
  | v, [] => v
  | _, w :: rest => walkEnd w rest

def walkParity {V : Type} (p : V → V → Bool) : V → List V → Bool
  | _, [] => false
  | v, w :: rest => xor (p v w) (walkParity p w rest)

def phasesAlong {V : Type} (p : V → V → Bool) (phase : V → Bool) : V → List V → Prop
  | _, [] => True
  | v, w :: rest => p v w = xor (phase v) (phase w) ∧ phasesAlong p phase w rest

theorem walkParityOfConsistentPhases {V : Type} (p : V → V → Bool) (phase : V → Bool)
    (start : V) (vertices : List V) (consistent : phasesAlong p phase start vertices) :
    walkParity p start vertices = xor (phase start) (phase (walkEnd start vertices)) := by
  induction vertices generalizing start with
  | nil =>
      cases h : phase start <;> simp [walkParity, walkEnd, h]
  | cons next rest ih =>
      change p start next = xor (phase start) (phase next) ∧ phasesAlong p phase next rest
        at consistent
      simp only [walkParity, walkEnd, consistent.1, ih next consistent.2]
      cases phase start <;> cases phase next <;> cases phase (walkEnd next rest) <;> decide

theorem triangleOfForcedFlipsIsInconsistent (a b c : Bool) :
    ¬ (xor a b = true ∧ xor b c = true ∧ xor c a = true) := by
  cases a <;> cases b <;> cases c <;> decide

theorem motherBudget (vertices types excess : Nat)
    (hdegree : 2 * types = 3 * vertices + excess) (hdim : types + 1 = vertices + 13) :
    vertices + excess = 24 := by
  omega

theorem componentBudget (degreeTwo degreeThree excess rank : Nat)
    (hboundary : 4 ≤ degreeTwo + excess) (hrank : 2 * rank = degreeThree + 2) :
    2 * rank + 2 ≤ degreeTwo + degreeThree + excess := by
  omega

theorem threeLargeComponentsExceedBudget (a b c : Nat)
    (ha : 8 ≤ a) (hb : 8 ≤ b) (hc : 8 ≤ c) : 22 < a + b + c := by
  omega

theorem usableLineForTwoComponents (good : Nat)
    (hgood : 2 ≤ good) (hunavailable : Nat) (hbad : hunavailable ≤ 1) :
    hunavailable < good := by
  omega

theorem commonLinesWithRankTwo (intersection a b : Nat)
    (ha : 6 ≤ a) (hb : 3 ≤ b) (hunion : a + b ≤ 7 + intersection) :
    2 ≤ intersection := by
  omega

theorem commonLinesWithRankThree (intersection a b : Nat)
    (ha : 5 ≤ a) (hb : 5 ≤ b) (hunion : a + b ≤ 7 + intersection) :
    3 ≤ intersection := by
  omega

def fanoSelectedLabels (selection : Nat) : List Nat :=
  ((List.range 7).filter selection.testBit).map (· + 1)

def fanoZeroSumSelections : List (List Nat) :=
  ((List.range 128).map fanoSelectedLabels).filter (fun labels => labels.foldl Nat.xor 0 == 0)

set_option maxRecDepth 4096 in
theorem fanoZeroSumWeightCounts :
    (List.range 8).map (fun weight => (fanoZeroSumSelections.filter (·.length == weight)).length) =
      [1, 0, 0, 7, 7, 0, 0, 1] := by
  decide

end BergeFulkerson.Round210
