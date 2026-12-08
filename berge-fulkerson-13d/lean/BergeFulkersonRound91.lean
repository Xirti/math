import Lean

namespace BergeFulkersonRound91

theorem pairedSlotDifference
    (first second third fourth all four bothFirst bothSecond rest : Nat)
    (halfCapacity : first + second + third + fourth = 2 * all)
    (marginalFirst : 2 * first + 2 * second = 2 * four + 2 * bothFirst + rest)
    (marginalSecond : 2 * third + 2 * fourth = 2 * four + 2 * bothSecond + rest) :
    bothFirst + 2 * all = bothSecond + 2 * first + 2 * second := by
  omega

theorem twoPortLowerBound
    (cut capacity first second : Nat)
    (oddShift : capacity + 2 ≤ cut + capacity + first + second - 2 * first) :
    first + 2 ≤ cut + second := by
  omega

theorem lightBundleCut (cut first : Nat) (bound : first + 2 ≤ cut + 1) :
    first + 1 ≤ cut := by
  omega

theorem heavyBundleCut (half cut first second : Nat)
    (heaviest : first + 1 = half) (bound : first + 2 ≤ cut + second) :
    2 * half ≤ cut + first + second := by
  omega

theorem enoughEmptySlots (r half four empty : Nat)
    (halfWithinDegree : half ≤ r) (slots : empty + 2 * half = 2 * r + four) :
    four ≤ empty := by
  omega

theorem largeShoreHalfCapacity (r half cut : Nat)
    (strict : r + 2 ≤ cut) (portRemoval : cut + 2 * half ≤ 3 * r + 2) :
    half ≤ r := by
  omega

theorem oppositeShoreDimensionBudget (vertices edges : Nat)
    (largeShore : 7 ≤ vertices) (interiorDegree : 3 * vertices ≤ 2 * edges + 4) :
    vertices + 2 ≤ edges := by
  omega

theorem oddCutTripleSlots (r singles triples : Nat)
    (slots : singles + triples = 2 * r)
    (crossings : singles + 3 * triples = 2 * (r + 2)) : triples = 2 := by
  omega

theorem oddCutSingletonMarginal (weight singles omitting including : Nat)
    (positiveWeight : 1 ≤ weight) (triples : omitting + including = 2)
    (portMarginal : singles + including = 2 * weight) :
    singles = 2 * (weight - 1) + omitting := by
  omega

private def states : List (Nat × Nat) :=
  [(0, 0), (0, 1), (0, 2), (0, 3), (1, 1),
   (1, 2), (1, 3), (2, 2), (2, 3), (3, 3)]

private def hasState (family first second : Nat) : Bool :=
  states.zipIdx.any fun (ends, index) =>
    ends == (min first second, max first second) && family.testBit index

private def isStateFamily (family : Nat) : Bool :=
  let coversEveryPair := states.all fun (first, second) =>
    first == second || hasState family first first ||
      hasState family first second || hasState family second second
  let canExchange := (List.range 4).all fun first =>
    let incident := (List.range 4).filter fun second => hasState family first second
    incident.length != 1 &&
      (incident.length != 2 || !hasState family first first ||
        incident.any fun second => second != first && hasState family second second)
  coversEveryPair && canExchange

private def allStateFamiliesIntersect : Bool :=
  let families := (List.range (2 ^ states.length)).filter isStateFamily
  families.all fun first =>
    families.all fun second => first &&& second != 0

theorem twoUnitStateIntersection : allStateFamiliesIntersect = true := by
  native_decide

private def port (triangle neighbor : Nat) : Nat :=
  3 * triangle + if neighbor < triangle then neighbor else neighbor - 1

private def triangleEdges : List (Nat × Nat × Nat) :=
  (List.range 4).flatMap fun triangle =>
    (List.range 3).map fun i =>
      (3 * triangle + i, 3 * triangle + (i + 1) % 3, 1)

private def bundleEdges : List (Nat × Nat × Nat) :=
  (List.range 4).flatMap fun i =>
    ((List.range 4).filter fun j => i < j).map fun j => (port i j, port j i, 2)

private def cutWeight (edges : List (Nat × Nat × Nat)) (shore : Nat) : Nat :=
  ((edges.filter fun (u, v, _) => shore.testBit u != shore.testBit v).map
    fun (_, _, weight) => weight).sum

private def hasStrictOddCuts : Bool :=
  (List.range (2 ^ 12)).all fun shore =>
    let size := ((List.range 12).filter shore.testBit).length
    if 3 ≤ size && size ≤ 9 && size % 2 == 1 then
      cutWeight (triangleEdges ++ bundleEdges) shore ≥ 6
    else true

theorem fourDoubledBundlesStrict : hasStrictOddCuts = true := by
  native_decide

private def zeroVertexClosure : List (Nat × Nat × Nat) :=
  ((triangleEdges ++ bundleEdges).filter fun (u, v, _) => u < 6 && v < 6) ++
    [(port 0 2, port 0 3, 2), (port 1 2, port 1 3, 2)]

theorem fourDoubledBundlesClosureFails : cutWeight zeroVertexClosure 7 = 2 := by
  native_decide

end BergeFulkersonRound91
