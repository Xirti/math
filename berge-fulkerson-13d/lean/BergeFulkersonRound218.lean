import Lean

namespace BergeFulkerson.Round218

theorem splitLayerBudget (incoming outgoing horizontal : Nat)
    (hin : 3 ≤ incoming) (hout : 3 ≤ outgoing)
    (hcount : incoming + outgoing + horizontal ≤ 7)
    (hdegree : 8 ≤ incoming + outgoing + 2 * horizontal) :
    incoming = 3 ∧ outgoing = 3 ∧ horizontal = 1 := by
  omega

theorem twoRelayCutSizes (a b c d : Nat)
    (hin : a + b = 3) (hleft : a + c = 3) (hright : b + d = 3) :
    (a + d + 1) % 2 = 1 ∧ (b + c + 1) % 2 = 1 := by
  omega

theorem threeBundlesOfFourLabels (a b c : Nat)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (hcount : a + b + c ≤ 4) :
    (a = 1 ∧ b = 1) ∨ (a = 1 ∧ c = 1) ∨ (b = 1 ∧ c = 1) := by
  omega

theorem fourBranches (branches leaves edges : Nat)
    (hvertices : branches + leaves = 10)
    (hedges : edges = 9) (hdegree : 3 * branches + leaves = 2 * edges) :
    branches = 4 := by
  omega

theorem saturatedExpandedCore
    (cut subdivisions remainder excess : Nat)
    (hcut : 3 ≤ cut ∧ cut ≤ 5)
    (hbudget : 2 * subdivisions + remainder + excess = cut + 2)
    (heven : remainder % 2 = 0) :
    subdivisions ≤ 3 ∧ (subdivisions = 3 → remainder = 0 ∧ excess + 4 = cut) := by
  omega

def evenSums (cells : Nat × Nat × Nat × Nat) : Bool :=
  let (a, b, c, d) := cells
  [a + b, a + c, b + d, c + d].all (fun sum => sum > 0 && sum % 2 == 0)

def crossingTables (total : Nat) : List (Nat × Nat × Nat × Nat) :=
  (List.range (total + 1)).flatMap fun a =>
    (List.range (total - a + 1)).flatMap fun b =>
      (List.range (total - a - b + 1)).filterMap fun c =>
        let d := total - a - b - c
        if ([a, b, c, d].filter (· > 0)).length ≥ 3 && evenSums (a, b, c, d)
        then some (a, b, c, d) else none

theorem fourTypeCrossingTables :
    crossingTables 4 = [(1, 1, 1, 1)] ∧
    crossingTables 6 =
      [(0, 2, 2, 2), (1, 1, 1, 3), (1, 1, 3, 1), (1, 3, 1, 1),
       (2, 0, 2, 2), (2, 2, 0, 2), (2, 2, 2, 0), (3, 1, 1, 1)] := by
  decide

end BergeFulkerson.Round218
