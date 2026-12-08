import Lean

namespace BergeFulkersonRound183

theorem barrierNeedsAnExternalJoin (barrier ports : Nat)
    (required : barrier ≤ ports) (insidePair : ports + 2 ≤ barrier) :
    False := by
  omega

theorem noTriangleWhenFiveLabels (triangle labels : Nat)
    (host : 12 = 7 + triangle + labels) (five : labels = 5) :
    triangle = 0 := by
  omega

theorem oneTriangleWhenFourLabels (triangle labels : Nat)
    (host : 12 = 7 + triangle + labels) (four : labels = 4) :
    triangle = 1 := by
  omega

theorem parallelStretchExceedsVertexBudget (originalEdges stretches order : Nat)
    (fiveOriginal : 5 ≤ originalEdges)
    (extraStretch : originalEdges + 1 ≤ stretches)
    (orderEq : order = 10 + 2 * stretches) :
    22 ≤ order := by
  omega

private abbrev Edge := Nat × Nat

private def adjacent (edges : List Edge) (u v : Nat) : Bool :=
  edges.contains (u, v) || edges.contains (v, u)

private def matchable (edges : List Edge) : Nat → List Nat → Bool
  | _, [] => true
  | 0, _ :: _ => false
  | fuel + 1, u :: rest =>
      rest.any fun v =>
        adjacent edges u v && matchable edges fuel (rest.filter (· != v))

private def ring : List Nat := List.range 5
private def core : List Nat := List.range 10
private def outerRing : List Edge := ring.map fun i => (i, (i + 1) % 5)
private def innerRing : List Edge := ring.map fun i => (i + 5, 5 + (i + 2) % 5)
private def spokes : List Edge := ring.map fun i => (i, i + 5)
private def petersen : List Edge := outerRing ++ innerRing ++ spokes

theorem petersenPairDeletion :
    core.all (fun u => core.all (fun v =>
      u == v || matchable petersen 5 (core.filter fun p => p != u && p != v))) = true := by
  native_decide

private def neighbors (u : Nat) : List Nat :=
  core.filter (adjacent petersen u)

theorem petersenClosedNeighborhoodDeletion :
    core.all (fun u =>
      matchable petersen 3 (core.filter fun v => v != u && !adjacent petersen u v)) = true := by
  native_decide

theorem internalTriangleCannotUseAllPorts (imbalance available : Nat)
    (removed : imbalance = 2) (survivingTerminal : available ≤ 1)
    (necessary : imbalance ≤ available) :
    False := by
  omega

private def closedFiveWalks : List (List Nat) :=
  core.flatMap fun v0 =>
    (neighbors v0).flatMap fun v1 =>
      (neighbors v1).flatMap fun v2 =>
        (neighbors v2).flatMap fun v3 =>
          ((neighbors v3).filter (adjacent petersen v0)).map fun v4 =>
            [v0, v1, v2, v3, v4]

theorem allClosedFiveWalksHaveFiveVertices :
    closedFiveWalks.all (fun row => row.eraseDups.length == 5) = true := by
  native_decide

private def a (i : Nat) : Nat := 10 + 2 * i
private def b (i : Nat) : Nat := 11 + 2 * i

private def stretched : List Edge :=
  innerRing ++ spokes ++ ring.flatMap fun i => [(i, a i), (a i, b i), (b i, (i + 1) % 5)]

private def newEdge (i : Nat) : Edge := (a ((i + 4) % 5), b i)

private def canUseExactly (selected : List Nat) : Bool :=
  let e := selected.map newEdge
  let remaining := (List.range 20).filter fun v =>
    !(e.any fun edge => edge.1 == v || edge.2 == v)
  matchable stretched 10 remaining

theorem sharpnessNoSingleNewEdge :
    ring.all (fun i => !canUseExactly [i]) = true := by
  native_decide

theorem sharpnessExactlyAdjacentPairs :
    ring.all (fun i => ring.all (fun j =>
      i == j || canUseExactly [i, j] == ((i + 1) % 5 == j || (j + 1) % 5 == i))) = true := by
  native_decide

theorem sharpnessAllFiveFeasible :
    canUseExactly ring = true := by
  native_decide

end BergeFulkersonRound183
