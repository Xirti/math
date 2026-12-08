import Lean

namespace BergeFulkersonRound178

theorem jointCrossingBudget (r a h q : Nat)
    (parity : q % 2 = a % 2) (packed : q+1 ≤ r+2*h+a)
    (enoughSlack : r+2*h ≤ 4*a*h+2) :
    q ≤ a*(4*h+1) := by
  have fourTimes : 4*a*h = 2*(2*(a*h)) := by
    rw [Nat.mul_assoc 4 a h]
    omega
  rw [fourTimes] at enoughSlack
  rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm a 4, fourTimes]
  omega

theorem nineDegreeSaturatedCut (h sum : Nat)
    (nontrivial : 1 ≤ h) (oddCrossings : sum % 2 = 0)
    (packed : sum ≤ 10+2*h) (blocksUnit : 8*h+2 < sum) :
    h=1 ∧ sum=12 := by omega

theorem exteriorParityGap (d lost exterior : Nat)
    (activeRatioGap : 2*d+1 ≤ lost) (crossingBudget : 2*lost ≤ 2*d+exterior) :
    2*d+2 ≤ exterior := by omega

theorem minimumHalfSlackEliminatesExterior (r h tau : Nat)
    (required : 4 ≤ tau) (capacity : tau+2*h+2 ≤ r)
    (minimumHalfSlack : r ≤ 2*h+5) : False := by omega

theorem twoFlipsFailWithUnion (first second both : Int)
    (bothNonnegative : 0 ≤ both) (mass : 0 < first+second+both)
    (firstCut : 7*first+5*second+11*both ≤ 5*(first+second+both))
    (secondCut : 5*first+7*second+11*both ≤ 5*(first+second+both)) :
    False := by omega

theorem fifthDegreeLightDeficit (lights high4 high5 heavyPairVertices : Nat)
    (budget : 2*lights+high4+high5+heavyPairVertices=44)
    (manyLights : 21 ≤ lights) :
    high4+heavyPairVertices ≤ 2 := by omega

theorem fiveDegreeIrregularCount (a k c : Nat)
    (total : a+k+c=12) (largePresent : 1 ≤ a)
    (smallPresent : 5 ≤ k) (irregular : 6 ≤ c) :
    a=1 ∧ k=5 ∧ c=6 := by omega

theorem sixRowFractionalDegrees (low p q : Nat)
    (fractionalPart : p=2+low) (complement : p+q=6)
    (bothNonzero : 2≤p ∧ 2≤q)
    (supportNotDegreeTwo : 2<p ∧ 2<q) :
    low=1 ∧ p=3 ∧ q=3 := by omega

theorem quarterBridgeSide (crossing : Nat)
    (scaleFour : 4+crossing ≥ 13) :
    9 ≤ crossing := by omega

theorem lastTwelveDimensionalDegree (r tNum tDen : Nat)
    (remainingDegree : r=4) (denominator : 0<tDen)
    (allowed : tNum*2=tDen ∨ tNum*3=2*tDen ∨ tNum*4=3*tDen)
    (quarterCaseClosed : tNum*4≠3*tDen) :
    r=4 ∧ (tNum*2=tDen ∨ tNum*3=2*tDen) := by omega


private def nineDegreeRows : List (List (Nat × Nat)) :=
  [[(1,10), (2,9), (3,8), (4,7), (5,6), (12,21), (13,20), (14,19), (15,18), (16,17), (0,42), (11,43), (22,23), (24,25), (26,27), (28,29), (30,31), (32,33), (34,35), (36,37), (38,39), (40,41)],
   [(0,6), (1,5), (2,4), (7,10), (8,9), (11,17), (12,16), (13,15), (18,21), (19,20), (3,25), (14,35), (22,26), (23,24), (27,28), (29,30), (31,32), (33,36), (34,37), (38,40), (39,41), (42,43)],
   [(0,8), (1,7), (2,6), (3,5), (9,10), (11,19), (12,18), (13,17), (14,16), (20,21), (15,37), (4,41), (22,25), (23,26), (24,27), (28,31), (29,32), (30,33), (34,36), (35,38), (39,42), (40,43)],
   [(0,10), (1,9), (2,8), (3,7), (4,6), (11,21), (12,20), (13,19), (14,18), (15,17), (5,33), (16,39), (22,27), (23,25), (24,26), (28,32), (29,31), (30,34), (35,37), (36,40), (38,43), (41,42)],
   [(0,1), (2,10), (3,9), (4,8), (5,7), (11,12), (13,21), (14,20), (15,19), (16,18), (6,34), (17,40), (22,28), (23,27), (24,29), (25,30), (26,31), (32,35), (33,37), (36,41), (38,42), (39,43)],
   [(0,3), (4,10), (5,9), (6,8), (11,14), (15,21), (16,20), (17,19), (2,23), (12,27), (13,29), (1,31), (7,32), (18,38), (22,24), (25,26), (28,30), (33,34), (35,36), (37,39), (40,42), (41,43)],
   [(0,5), (1,4), (2,3), (6,10), (7,9), (11,16), (12,15), (13,14), (17,21), (18,20), (8,26), (19,36), (22,29), (23,28), (24,30), (25,27), (31,33), (32,34), (35,42), (37,43), (38,41), (39,40)],
   [(0,7), (1,6), (2,5), (3,4), (8,10), (11,18), (12,17), (13,16), (14,15), (19,21), (9,24), (20,30), (22,31), (23,29), (25,28), (26,32), (27,38), (33,39), (34,40), (35,41), (36,43), (37,42)],
   [(0,9), (1,8), (2,7), (3,6), (4,5), (11,20), (12,19), (13,18), (14,17), (15,16), (10,22), (21,28), (23,30), (24,31), (25,29), (26,33), (27,39), (32,38), (34,41), (35,43), (36,42), (37,40)]]

private def firstCycle : List Nat := [1, 10, 22, 23, 2, 9, 24, 25, 3, 8, 26, 27, 12, 21, 28, 29, 13, 20, 30, 31]
private def secondCycle : List Nat := [4, 7, 32, 33, 5, 6, 34, 35, 14, 19, 36, 37, 15, 18, 38, 39, 16, 17, 40, 41]

private def canonicalEdge (u v : Nat) : Nat × Nat := (min u v, max u v)

private def cyclePhase (cycle : List Nat) (offset : Nat) : List (Nat × Nat) :=
  (List.range (cycle.length / 2)).map fun i =>
    canonicalEdge cycle[2*i+offset]! cycle[(2*i+offset+1) % cycle.length]!

private def flipOn (matching : List (Nat × Nat)) (cycle : List Nat) : List (Nat × Nat) :=
  (matching.filter fun e => !(cyclePhase cycle 0).contains e) ++ cyclePhase cycle 1

private def perfectOn44 (row : List (Nat × Nat)) : Bool :=
  row.length == 22 &&
  (List.range 44).all (fun v => (row.filter fun e => e.1 == v || e.2 == v).length == 1)

private def crossing (cut : Nat → Bool) (edges : List (Nat × Nat)) : Nat :=
  (edges.filter fun e => cut e.1 != cut e.2).length

private def shoreW (v : Nat) : Bool := v < 11
private def shoreV (v : Nat) : Bool := 11 ≤ v && v < 22

set_option maxRecDepth 4096 in
theorem nineDegreeSimpleFactorization :
    nineDegreeRows.length = 9 ∧ nineDegreeRows.all perfectOn44 = true ∧
    nineDegreeRows.flatten.Nodup ∧
    nineDegreeRows.flatten.all (fun e => e.1 < e.2 && e.2 < 44) = true := by native_decide

theorem nineDegreeAlternatingCircles :
    (firstCycle ++ secondCycle).Nodup ∧
    ([firstCycle, secondCycle].all fun cycle =>
      (cyclePhase cycle 0).all (nineDegreeRows.head!.contains ·) &&
      (cyclePhase cycle 1).all (fun e =>
        nineDegreeRows.flatten.contains e && !nineDegreeRows.head!.contains e)) = true := by
  native_decide

theorem nineDegreeOppositeBlockers :
    let m := nineDegreeRows.head!
    let n := flipOn m firstCycle
    let k := flipOn m secondCycle
    let both := flipOn n secondCycle
    let edges := nineDegreeRows.flatten
    crossing shoreW edges = 11 ∧ crossing shoreV edges = 11 ∧
    [crossing shoreW m, crossing shoreW n, crossing shoreW k, crossing shoreW both] = [1,7,5,11] ∧
    [crossing shoreV m, crossing shoreV n, crossing shoreV k, crossing shoreV both] = [1,5,7,11] ∧
    ([n,k,both].all fun row => perfectOn44 row && row.contains (0,42)) = true := by
  native_decide

end BergeFulkersonRound178
