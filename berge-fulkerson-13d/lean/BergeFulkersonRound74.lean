import Lean

namespace BergeFulkerson.Round74

theorem oddCutSurvivesFewLightEdges
    (degree cut crossing light remaining : Int)
    (strictCut : degree + 2 ≤ cut) (oddCrossing : crossing % 2 = 1)
    (remainingValue : remaining = cut - crossing) (lightBound : light ≤ 7 - degree)
    (heavySurvives : crossing - light ≤ remaining)
    (remainingParity : remaining % 2 = (degree - 1) % 2) :
    degree - 1 ≤ remaining := by
  by_cases few : crossing ≤ 3
  · omega
  · have atLeastFive : 5 ≤ crossing := by omega
    have almost : degree - 2 ≤ remaining := by omega
    omega

theorem fifthDegreeThreeLightFailureForcesEquality
    (cut crossing light remaining : Int)
    (strictCut : 7 ≤ cut) (oddCrossing : crossing % 2 = 1)
    (remainingValue : remaining = cut - crossing) (lightBound : light ≤ 3)
    (heavySurvives : crossing - light ≤ remaining) (failure : remaining ≤ 2) :
    crossing = 5 ∧ light = 3 ∧ remaining = 2 := by
  omega

theorem oddComponentDeficitBudget
    (base components separator exposed exceptional separatorExceptional
      componentExceptional componentCut : Int)
    (deficiency : components - separator = exposed)
    (cutBudget : componentCut ≤ base * separator - separatorExceptional)
    (exceptionalBudget : componentExceptional ≤ exceptional - separatorExceptional) :
    base * exposed - exceptional + 2 * separatorExceptional ≤
      base * components - componentExceptional - componentCut := by
  have expanded : base * exposed = base * components - base * separator := by
    rw [← deficiency, Int.mul_sub]
  omega

private def isWeakComponent (component : Int × Int) : Bool :=
  decide (component.1 + component.2 = 1)

theorem cubicDeficitsBoundedByTwiceWeakComponents
    (components : List (Int × Int))
    (oddPortBudget : ∀ c ∈ components, 0 ≤ c.1 + c.2 ∧ (c.1 + c.2) % 2 = 1) :
    (components.map (fun c => 3 - c.1 - c.2)).sum ≤
      2 * (components.countP isWeakComponent : Int) := by
  induction components with
  | nil => simp
  | cons first rest ih =>
    have firstBudget := oddPortBudget first (by simp)
    have tailBudget : ∀ c ∈ rest, 0 ≤ c.1 + c.2 ∧ (c.1 + c.2) % 2 = 1 := by
      intro c member
      exact oddPortBudget c (List.mem_cons_of_mem first member)
    have previous := ih tailBudget
    by_cases weak : first.1 + first.2 = 1
    · simp only [List.map_cons, List.sum_cons, List.countP_cons, isWeakComponent, weak,
        decide_true, if_true]
      omega
    · simp only [List.map_cons, List.sum_cons, List.countP_cons, isWeakComponent, weak,
        decide_false, Bool.false_eq_true, if_false, Nat.add_zero]
      omega

theorem criticalComponentSize
    (size exceptional cutInHeavy cutInSupport deficit : Int)
    (nontrivialCut : 8 ≤ cutInHeavy + cutInSupport)
    (supportBudget : cutInSupport ≤ size + exceptional)
    (deficitValue : deficit = 3 - exceptional - cutInHeavy) :
    5 + deficit ≤ size := by
  omega

theorem cubicSupportCannotHaveDeficiencyThroughTwentyVertices
    (vertices exposed weak : Int)
    (verticesBound : vertices ≤ 20) (positiveDeficiency : 2 ≤ exposed)
    (cutBudget : 3 * exposed ≤ 2 * weak) (sizeBudget : 7 * weak ≤ vertices) :
    False := by
  omega

theorem degreeSixTwoExceptionalVertices
    (vertices separator exposed weak separatorExceptional : Int)
    (verticesBound : vertices ≤ 16) (separatorNonnegative : 0 ≤ separator)
    (exceptionalNonnegative : 0 ≤ separatorExceptional)
    (deficiencyPositive : 2 ≤ exposed) (deficiencyEven : exposed % 2 = 0)
    (cutBudget : 3 * exposed - 2 + 2 * separatorExceptional ≤ 2 * weak)
    (sizeBudget : 2 * separator + exposed + 6 * weak ≤ vertices) :
    exposed = 2 ∧ weak = 2 ∧ separatorExceptional = 0 ∧ separator ≤ 1 := by
  omega

theorem degreeSixFourExceptionalVertices
    (separator exposed weak separatorExceptional : Int)
    (separatorNonnegative : 0 ≤ separator)
    (exceptionalNonnegative : 0 ≤ separatorExceptional)
    (deficiencyPositive : 2 ≤ exposed) (deficiencyEven : exposed % 2 = 0)
    (cutBudget : 3 * exposed - 4 + 2 * separatorExceptional ≤ 2 * weak)
    (sizeBudget : 2 * separator + exposed + 6 * weak ≤ 14) :
    exposed = 2 ∧
      ((weak = 1 ∧ separatorExceptional = 0 ∧ separator ≤ 3) ∨
       (weak = 2 ∧ separator = 0)) := by
  omega

theorem twoThirdsCoefficientsAtAnEdgeForceEvenness (capacity uses : Int)
    (saturation : 3 * capacity = 2 * uses) : capacity % 2 = 0 := by
  omega

theorem highSimpleDegreeBoundsEdgeCapacity (capacity complement : Int)
    (coefficientBound : 3 * capacity ≤ 2 * (capacity + complement))
    (complementUnit : complement = 1) :
    capacity ≤ 2 := by
  omega

theorem mergedClosureLowersConeDimension
    (vertices edges newVertices newEdges oldDimension newDimension : Int)
    (removedVertices : newVertices = vertices - 2)
    (removedTypes : newEdges ≤ edges - 4)
    (oldRank : oldDimension = edges - vertices + 1)
    (newRankBound : newDimension ≤ newEdges - newVertices + 2) :
    newDimension ≤ oldDimension - 1 := by
  omega

theorem onlyThreeOrFourCommonPartners
    (common : Int) (minimumCommon : 1 ≤ common) (maximumCommon : common ≤ 4)
    (degreeBudget : 2 * common ≤ 4 * (common - 1))
    (hasTwoDifferentRemainingPairs : 2 ≤ common - 1) :
    common = 3 ∨ common = 4 := by
  omega

theorem twoOddPathsNeedLightEnds
    (pathIndexSum internalEnds outsideEnds : Int)
    (nonexposableBudget : pathIndexSum + 10 ≤ 2 * internalEnds + pathIndexSum + outsideEnds) :
    10 - 2 * internalEnds ≤ outsideEnds := by
  omega

theorem fourComplementColumnsSplitEvenCyclesInPairs
    (leftUse rightUse columns : Nat)
    (leftAtLeastTwo : 2 ≤ leftUse) (rightAtLeastTwo : 2 ≤ rightUse)
    (oppositeDirections : leftUse + rightUse = columns)
    (independenceBound : columns ≤ 4) :
    columns = 4 ∧ leftUse = 2 ∧ rightUse = 2 := by
  omega

theorem onlySevenCrossingsRemainAboveHalfCoefficient
    (degree cut crossing : Int)
    (smallShore : crossing ≤ 7)
    (oddCrossing : crossing % 2 = 1)
    (belowTarget : cut - crossing < degree - 1)
    (strictlyAboveAverage : 2 * (cut - degree) > crossing - 1)
    (oddShoreParity : cut % 2 = degree % 2) :
    crossing = 7 ∧ cut = degree + 4 := by
  omega

private abbrev SmallEdge := Nat × Nat

private def sevenEdges : List SmallEdge :=
  (List.range 7).flatMap fun u =>
    ((List.range 7).filter fun v => u < v).map fun v => (u, v)

private def redAnchors : List SmallEdge := [(0, 1), (2, 3), (4, 5)]
private def blueAnchors : List SmallEdge := [(1, 2), (3, 4), (0, 5)]
private def excludedDiameters : List SmallEdge := [(0, 3), (1, 4), (2, 5)]

private def optionalEdges (anchors : List SmallEdge) : List SmallEdge :=
  sevenEdges.filter fun edge =>
    !anchors.contains edge && !excludedDiameters.contains edge

private def selectedEdges (anchors : List SmallEdge) (mask : Nat) : List SmallEdge :=
  (optionalEdges anchors).zipIdx.filterMap fun (edge, i) =>
    if mask.testBit i then some edge else none

private def allShoreEdges (anchors : List SmallEdge) (mask : Nat) : List SmallEdge :=
  anchors ++ selectedEdges anchors mask

private def reachableLabels (edges : List SmallEdge) : Nat → List Nat
  | 0 => [0]
  | steps + 1 =>
    let reached := reachableLabels edges steps
    (List.range 7).filter fun v =>
      reached.contains v || edges.any fun (u, w) =>
        (v == u && reached.contains w) || (v == w && reached.contains u)

private def isConnectedShore (edges : List SmallEdge) : Bool :=
  (reachableLabels edges 6).length == 7

private def isSparseShore (anchors : List SmallEdge) (mask : Nat) : Bool :=
  let extra := selectedEdges anchors mask
  let edges := anchors ++ extra
  let degree v := edges.countP fun edge => edge.1 == v || edge.2 == v
  (List.range 7).all (fun v => 2 ≤ degree v) && isConnectedShore edges &&
    extra.all fun edge =>
      degree edge.1 == 2 || degree edge.2 == 2 ||
        !isConnectedShore (edges.filter (· != edge))

private def sparseShoreMasks (anchors : List SmallEdge) : List Nat :=
  (List.range (2 ^ (optionalEdges anchors).length)).filter (isSparseShore anchors)

private def labelSubsets : Nat → List Nat → List (List Nat)
  | 0, _ => [[]]
  | _ + 1, [] => []
  | k + 1, v :: rest =>
    (labelSubsets k rest).map (v :: ·) ++ labelSubsets (k + 1) rest

private def fourLabels : List (List Nat) := labelSubsets 4 (List.range 7)

private def matchesFourLabels (edges : List SmallEdge) : List Nat → Bool
  | [a, b, c, d] =>
    (edges.contains (a, b) && edges.contains (c, d)) ||
    (edges.contains (a, c) && edges.contains (b, d)) ||
    (edges.contains (a, d) && edges.contains (b, c))
  | _ => false

private def matchableFourLabels (anchors : List SmallEdge) (mask : Nat) : List Nat :=
  let edges := allShoreEdges anchors mask
  fourLabels.zipIdx.filterMap fun (labels, index) =>
    if matchesFourLabels edges labels then some index else none

theorem sevenVertexCertificateDomainSizes :
    (optionalEdges redAnchors).length = 15 ∧ (optionalEdges blueAnchors).length = 15 ∧
    (sparseShoreMasks redAnchors).length = 280 ∧ (sparseShoreMasks blueAnchors).length = 280 ∧
    fourLabels.length = 35 := by native_decide

private def compatibleShoreMasks (red blue : Nat) : Bool :=
  (matchableFourLabels redAnchors red).any (matchableFourLabels blueAnchors blue).contains

theorem sevenVertexAnchoredCommonFourCertificate :
    ((sparseShoreMasks redAnchors).all fun red =>
      (sparseShoreMasks blueAnchors).all (compatibleShoreMasks red)) = true := by
  native_decide

theorem anchoredSparseShoresShareAFourSet (red blue : Nat)
    (redBound : red < 2 ^ (optionalEdges redAnchors).length)
    (blueBound : blue < 2 ^ (optionalEdges blueAnchors).length)
    (redSparse : isSparseShore redAnchors red = true)
    (blueSparse : isSparseShore blueAnchors blue = true) :
    compatibleShoreMasks red blue = true := by
  have redMem : red ∈ sparseShoreMasks redAnchors :=
    List.mem_filter.mpr ⟨List.mem_range.mpr redBound, redSparse⟩
  have blueMem : blue ∈ sparseShoreMasks blueAnchors :=
    List.mem_filter.mpr ⟨List.mem_range.mpr blueBound, blueSparse⟩
  exact List.all_eq_true.mp
    (List.all_eq_true.mp sevenVertexAnchoredCommonFourCertificate red redMem) blue blueMem

private def redElevenCycle : List SmallEdge :=
  (0, 10) :: (List.range 10).map (fun v => (v, v + 1))

private def blueElevenOrder : List Nat := [0, 2, 4, 1, 6, 3, 8, 5, 10, 7, 9]

private def blueElevenCycle : List SmallEdge :=
  (List.range 11).map fun i =>
    let u := blueElevenOrder[i]!
    let v := blueElevenOrder[(i + 1) % 11]!
    (min u v, max u v)

theorem elevenCyclePairHasNoCommonFourSet :
    ((labelSubsets 4 (List.range 11)).any (fun labels =>
      matchesFourLabels redElevenCycle labels && matchesFourLabels blueElevenCycle labels)) =
        false := by native_decide

private def redColors : List Nat := [1, 2, 3, 1, 2, 1, 2, 3, 1, 2, 3]
private def blueColors : List Nat := [3, 2, 1, 2, 1, 3, 1, 2, 3, 2, 1]
private def seamColors : List Nat := [2, 3, 1, 2, 3, 3, 3, 1, 2, 3, 1]

private def threeDifferent (a b c : Nat) : Bool :=
  a != b && a != c && b != c

theorem elevenCyclePairColoringCertificate :
    ((List.range 11).all fun i =>
      threeDifferent redColors[i]! redColors[(i + 10) % 11]! seamColors[i]! &&
      threeDifferent blueColors[i]! blueColors[(i + 10) % 11]! seamColors[blueElevenOrder[i]!]!) =
        true := by native_decide

theorem sevenShoreResidualCut
    (degree cut usedByFirst usedBySecond size : Int)
    (strengthenedCut : degree + size - 1 ≤ cut)
    (firstBound : usedByFirst ≤ size) (secondBound : usedBySecond ≤ size) :
    2 * degree - 2 ≤ 2 * cut - usedByFirst - usedBySecond := by
  omega

theorem twoSlotsWithFourMissingCrossings
    (shore first second : Int)
    (firstBound : first ≤ shore) (secondBound : second ≤ shore)
    (firstParity : first % 2 = shore % 2) (secondParity : second % 2 = shore % 2)
    (total : first + second = 2 * shore - 4) :
    (first = shore ∧ second = shore - 4) ∨
      (first = shore - 2 ∧ second = shore - 2) ∨
      (first = shore - 4 ∧ second = shore) := by
  omega

end BergeFulkerson.Round74
