import Lean

namespace BergeFulkerson.Round231

theorem twoHalfOwnersUseFullLabel (total own outside : Nat)
    (hcap : total ≤ 2) (hown : own = 2) (hsum : total = own + outside) :
    total = 2 ∧ outside = 0 := by
  omega

theorem absentHalfSlotCannotSeeTwoCrossings
    (twiceAlpha crossed labelSum : Nat)
    (hbudget : twiceAlpha + 2 ≤ 2)
    (hcut : crossed = 1 + 2 * twiceAlpha)
    (htwo : 2 ≤ labelSum) (hcross : labelSum ≤ crossed) :
    False := by
  omega

theorem twoHeavyCrossingsSpendExterior (width outside inside heavy : Nat)
    (hw : width = 7) (hsum : outside + inside = width)
    (hin : 3 ≤ inside) (hc : 2 ≤ heavy) (hlabel : 2 * heavy ≤ outside) :
    outside = 4 ∧ inside = 3 ∧ heavy = 2 := by
  omega

def threeSubsets (xs : List Nat) : List (List Nat) :=
  xs.flatMap fun a =>
    xs.flatMap fun b =>
      (xs.filter (fun c => a < b && b < c)).map (fun c => [a,b,c])

def pairs (xs : List Nat) : List (Nat × Nat) :=
  xs.flatMap fun a => (xs.filter (a < ·)).map (fun b => (a,b))

def triangle (es : List (Nat × Nat)) : Bool :=
  ((List.range 6).any fun a =>
    (List.range 6).any fun b =>
      (List.range 6).any fun c =>
        a < b && b < c && es.contains (a,b) && es.contains (b,c) && es.contains (a,c))

def degree (es : List (Nat × Nat)) (v : Nat) : Nat :=
  (es.filter fun (a,b) => a == v || b == v).length

def threeEdgeGraphs : List (List (Nat × Nat)) :=
  let es := (pairs (List.range 6)).toArray
  (threeSubsets (List.range es.size)).map (fun ids => ids.map (fun i => es[i]!))

theorem threeEdgeForestWithTwoCollisions :
    (threeEdgeGraphs.all fun es =>
      let degrees := (List.range 6).map (degree es)
      let many := (degrees.filter (fun d => 2 ≤ d)).length
      if !triangle es && 2 ≤ many then
        (degrees.filter (· == 2)).length == 2 &&
          (degrees.filter (· == 1)).length == 2
      else true) = true := by
  native_decide

end BergeFulkerson.Round231
