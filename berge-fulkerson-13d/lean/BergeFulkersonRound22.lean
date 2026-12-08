import Lean

namespace BergeFulkerson.Round22

theorem small_quotient_cut (original quotient repeated separated : Nat)
    (originalBound : 5 ≤ original) (quotientBound : quotient ≤ 4)
    (separationBound : separated ≤ 1)
    (comparison : original + repeated = quotient + separated) :
    original = 5 ∧ quotient = 4 ∧ repeated = 0 ∧ separated = 1 := by
  omega

theorem extend_marker_shore (previous next incident : Nat)
    (previousSize : previous = 5) (incidentBound : 2 ≤ incident)
    (cutChange : next + 2 * incident = previous + 3) :
    next ≤ 4 := by
  omega

theorem at_most_one_edge_between_markers (outside connecting : Nat)
    (cutSum : outside + 2 * connecting = 8) (originalBound : 5 ≤ outside) :
    connecting ≤ 1 := by
  omega

theorem opposite_edge_multiplicities (ab ac ad bc bd cd degree : Nat)
    (atA : ab + ac + ad = degree) (atB : ab + bc + bd = degree)
    (atC : ac + bc + cd = degree) (atD : ad + bd + cd = degree) :
    ab = cd ∧ ac = bd ∧ ad = bc := by
  omega

theorem one_split_pentagon (direct towardInside towardOutside : Nat)
    (degree : towardInside + towardOutside = 5)
    (insideCut : 5 ≤ direct + towardInside)
    (outsideCut : 5 ≤ direct + towardOutside) :
    5 ≤ direct + 2 := by
  omega

theorem two_split_pentagons_no_disjoint_full_shores
    (firstIn secondIn insideCut outsideCut between : Nat)
    (insideCount : insideCut = firstIn + secondIn)
    (insideBound : 5 ≤ insideCut) (outsideBound : 5 ≤ outsideCut)
    (degreeSum : insideCut + outsideCut + 2 * between = 10)
    (enlargedFirst : 5 + 2 * firstIn ≤ insideCut + 5)
    (enlargedSecond : 5 + 2 * secondIn ≤ insideCut + 5) :
    False := by
  omega

theorem five_regular_parallel_bound (parallel cut : Nat)
    (twoVertices : cut + 2 * parallel = 10) (cutBound : 5 ≤ cut) :
    parallel ≤ 2 := by
  omega

private def capSlot (port : Nat) : List Nat :=
  [port + 5, (port + 1) % 5, (port + 3) % 5]

private def capEnds (edge : Nat) : List Nat :=
  if edge < 5 then [edge, (edge + 1) % 5] else [edge - 5, 5]

theorem pentagon_cap_has_five_slots :
    (List.range 5).all (fun port =>
      let usedVertices := (capSlot port).flatMap capEnds
      (List.range 6).all (fun vertex => usedVertices.count vertex == 1)) = true ∧
    (List.range 10).all (fun edge =>
      ((List.range 5).flatMap capSlot).count edge == (if edge < 5 then 2 else 1)) = true := by
  native_decide

end BergeFulkerson.Round22
