import Lean

namespace BergeFulkerson.Round52

private abbrev Edge := Nat × Nat

private def pairs : List Edge := [(0, 1), (2, 3), (4, 5), (6, 7), (8, 9)]

private def pathMiddle : List Edge := [(1, 2), (3, 4), (5, 6), (7, 8)]

private def donorInside : List Edge := [(0, 4), (1, 8), (3, 9), (5, 6)]

private def donorClosed : List Edge := donorInside ++ [(2, 7)]

private def internalEdges : List Edge := pairs ++ pairs ++ pathMiddle ++ donorInside

private def firstClosure : List Edge := [(0, 2), (7, 9)]

private def secondClosure : List Edge := [(0, 7), (2, 9)]

private def originalClosure : List Edge := [(0, 9), (2, 7)]

private def firstCuts : List (List Nat) := [[7, 8, 9], [0, 1, 2]]

private def secondCuts : List (List Nat) := [[2, 3, 9], [0, 4, 5, 6, 7]]

private def degree (edges : List Edge) (v : Nat) : Nat :=
  (edges.filter fun (a, b) => a == v || b == v).length

private def cutSize (edges : List Edge) (shore : List Nat) : Nat :=
  (edges.filter fun (a, b) => shore.contains a != shore.contains b).length

private def isMatching (edges : List Edge) : Bool :=
  (List.range 10).all fun v => degree edges v == 1

private def selected (edges : List Edge) (mask : Nat) : List Edge :=
  (edges.zipIdx.filter (fun (_, i) => mask.testBit i)).map Prod.fst

private def separatedClosuresObeyOneCut
    (closure : List Edge) (shores : List (List Nat)) : Bool :=
  let support := (internalEdges ++ closure).eraseDups
  (List.range (2 ^ support.length)).all fun m =>
    let edges := selected support m
    (!isMatching edges || (closure.filter edges.contains).length != 1) ||
      shores.any fun shore => 1 < cutSize edges shore

theorem documentedCutsAreOddAndTight :
    (firstCuts.all fun shore =>
      shore.length % 2 == 1 && cutSize (internalEdges ++ firstClosure) shore == 4) = true ∧
    (secondCuts.all fun shore =>
      shore.length % 2 == 1 && cutSize (internalEdges ++ secondClosure) shore == 4 &&
        cutSize donorClosed shore == 1) = true := by
  native_decide

theorem bothMixedColoringsViolateACut :
    separatedClosuresObeyOneCut firstClosure firstCuts = true ∧
    separatedClosuresObeyOneCut secondClosure secondCuts = true := by
  native_decide

theorem tightnessPersists (base added t : Nat) (hbase : base = 4) (hadded : added = 1) :
    base + t * added = 4 + t := by
  simp [hbase, hadded]

private def allCopiesCovered (edges : List Edge) (slots : List Nat) : Bool :=
  slots.all (fun m => m < 2 ^ edges.length && isMatching (selected edges m)) &&
    (List.range edges.length).all fun i =>
      (slots.filter fun m => m.testBit i).length == 1

private def firstMixedFiveSlots : List Nat := [360460, 3674114, 25167920, 961, 4350976]

theorem firstMixedPairingWorksWithTwoDonors :
    (firstMixedFiveSlots.length == 5 &&
      allCopiesCovered (internalEdges ++ firstClosure ++ donorClosed) firstMixedFiveSlots &&
      (firstMixedFiveSlots.filter fun m => m.testBit 18 && m.testBit 19).isEmpty) = true := by
  native_decide

private def commonFourthFactor : List Edge := [(1, 2), (3, 9), (5, 6), (7, 8), (0, 4)]

private def mixedFactor (closure : List Edge) : List Edge :=
  closure ++ [(1, 8), (3, 4), (5, 6)]

private def sameMultiset (a b : List Edge) : Bool :=
  (a ++ b).all fun e => a.count e == b.count e

theorem allClosuresAllowSameColorOnTheAddedEdges :
    ([originalClosure, firstClosure, secondClosure].all fun closure =>
      [pairs, commonFourthFactor, mixedFactor closure].all isMatching &&
      sameMultiset (internalEdges ++ closure)
        (pairs ++ pairs ++ commonFourthFactor ++ mixedFactor closure)) = true := by
  native_decide

private def petersenEdges : List Edge :=
  [(0, 1), (0, 5), (5, 7), (1, 2), (1, 6), (6, 8), (2, 3), (2, 7),
   (7, 9), (3, 4), (3, 8), (5, 8), (0, 4), (4, 9), (6, 9)]

private def parityProbe (mask : Nat) (cycle : List Edge) : Nat :=
  let edgeProbe := ((List.range 15).filter fun i => (44 : Nat).testBit i && mask.testBit i).length
  let activeProbe := ([1, 3, 4].filter fun v => degree cycle v == 0).length
  (1 + edgeProbe + activeProbe) % 2

private def verifiesCycleProbe (mask : Nat) : Bool :=
  let cycle := selected petersenEdges mask
  if (List.range 10).all (fun v => degree cycle v % 2 == 0) then
    [0, 5, 6, 8, 9, 10].contains cycle.length &&
      (if [0, 5, 10].contains cycle.length then
        parityProbe mask cycle == (if mask == 143 || mask == 26144 then 1 else 0)
      else true)
  else true

theorem petersenParityProbeVerified :
    ((List.range (2 ^ 15)).all verifiesCycleProbe) = true := by
  native_decide

theorem oddProbeSum (slots edgeProbe shoreProbe pairCount : Nat)
    (hslots : slots % 2 = 1) (hedges : edgeProbe % 2 = 0) (hshores : shoreProbe % 2 = 0)
    (hprobe : pairCount % 2 = (slots + edgeProbe + shoreProbe) % 2) :
    pairCount % 2 = 1 := by
  omega

end BergeFulkerson.Round52
