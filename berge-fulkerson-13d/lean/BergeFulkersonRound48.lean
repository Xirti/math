import Lean

namespace BergeFulkerson.Round48

private abbrev Edge := Nat × Nat

private def petersenEdges : List Edge :=
  [(0, 1), (1, 2), (2, 3), (3, 4), (0, 4),
   (5, 7), (7, 9), (6, 9), (6, 8), (5, 8),
   (0, 5), (1, 6), (2, 7), (3, 8), (4, 9)]

private def phaseA : List Edge := [(2, 3), (6, 8), (7, 9)]
private def phaseB : List Edge := [(2, 7), (3, 8), (6, 9)]

private def afterA : List (List Edge) :=
  [[(0, 1), (2, 3), (4, 9), (5, 7), (6, 8)],
   [(0, 5), (1, 2), (3, 4), (6, 8), (7, 9)],
   [(0, 4), (1, 6), (2, 3), (5, 8), (7, 9)]]

private def afterB : List (List Edge) :=
  [[(0, 1), (2, 7), (3, 4), (5, 8), (6, 9)],
   [(0, 5), (1, 6), (2, 7), (3, 8), (4, 9)],
   [(0, 4), (1, 2), (3, 8), (5, 7), (6, 9)]]

private def incidentCount (vertex : Nat) (edges : List Edge) : Nat :=
  (edges.filter fun (u, v) => u == vertex || v == vertex).length

private def isMatchingOf (vertices : List Nat) (edges : List Edge) : Bool :=
  edges.all (fun edge => petersenEdges.contains edge &&
      vertices.contains edge.1 && vertices.contains edge.2) &&
    vertices.all (fun vertex => incidentCount vertex edges == 1)

private def comparePhases (before after : List Edge) (slots : List (List Edge)) : Bool :=
  let vertices := [2, 3, 6, 7, 8, 9]
  isMatchingOf vertices before && isMatchingOf vertices after &&
    (slots.length == 3) && slots.all (isMatchingOf (List.range 10)) &&
    petersenEdges.all (fun edge =>
      slots.flatten.count edge + after.count edge == 1 + before.count edge)

theorem alternatingHexagonRepairsBothPhases :
    comparePhases phaseA phaseB afterA = true ∧
    comparePhases phaseB phaseA afterB = true := by
  decide

private def cycleEdges (vertices : List Nat) : List Edge :=
  (vertices.zip (vertices.drop 1 ++ vertices.take 1)).map fun (u, v) =>
    (min u v, max u v)

private def fiveCycles : List (List Nat) :=
  [[0, 1, 2, 7, 5], [1, 2, 3, 8, 6], [5, 7, 9, 4, 3, 8],
   [0, 1, 6, 9, 7, 2, 3, 4], [0, 5, 8, 6, 9, 4]]

theorem fiveCycleDoubleCoverWithNoLongCycle :
    (fiveCycles.all fun cycle => cycle.length ≤ 8 &&
      cycle.Nodup && (cycleEdges cycle).all petersenEdges.contains) = true ∧
    (petersenEdges.all fun edge => (fiveCycles.flatMap cycleEdges).count edge == 2) =
      true := by
  decide

theorem tripleSlotCount (slots tripleSlots crossingMultiplicity : Nat)
    (degree : slots = crossingMultiplicity + 2)
    (crossings : slots + 2 * tripleSlots = 3 * crossingMultiplicity) :
    tripleSlots + 1 = crossingMultiplicity ∧ slots - tripleSlots = 3 := by
  omega

end BergeFulkerson.Round48
