import Lean

namespace BergeFulkersonRound92

theorem uniqueMinority (r imbalance major minor : Nat)
    (degree : 3 ≤ r) (nonzero : 1 ≤ imbalance)
    (cut : major + minor = r + 2)
    (balance : r * imbalance + minor = major) :
    imbalance = 1 ∧ major = r + 1 ∧ minor = 1 := by
  have upper : r * imbalance ≤ r + 2 := by omega
  have one : imbalance = 1 := by
    by_cases equal : imbalance = 1
    · exact equal
    · have lower : r * 2 ≤ r * imbalance := Nat.mul_le_mul_left r (by omega)
      rw [Nat.mul_comm r 2] at lower
      omega
  rw [one, Nat.mul_one] at balance
  omega

theorem localCrossingPatterns (major minor : Nat)
    (minorityCapacity : minor ≤ 1) (balance : major = minor + 1) :
    (major = 1 ∧ minor = 0) ∨ (major = 2 ∧ minor = 1) := by
  omega

theorem remainingLabels (r remaining : Nat) (cut : remaining + 3 = r + 2) :
    remaining + 1 = r := by
  omega

theorem mandatoryNeighborCapacity (r endpoints weight others : Nat)
    (cut : weight + others = r + 1) (othersPositive : endpoints ≤ others + 1) :
    weight + endpoints ≤ r + 2 := by
  omega

theorem interiorDegreeTotals (r endpoints cap : Nat)
    (majorityDegree : cap + (r + 1) = endpoints * r)
    (atLeastTwo : 2 ≤ endpoints) (positive : 1 ≤ r) :
    cap = (endpoints - 2) * r + (r - 1) := by
  have identity : endpoints = (endpoints - 2) + 2 := by omega
  have productIdentity := congrArg (fun value => value * r) identity
  change endpoints * r = (endpoints - 2 + 2) * r at productIdentity
  rw [Nat.add_mul, Nat.mul_comm 2 r] at productIdentity
  omega

theorem strictOrderDrop (b majority newSize oldSize : Nat)
    (interiorMajority : b < majority)
    (newOrder : newSize + 1 = 2 * b) (oldOrder : oldSize + 1 = 2 * majority) :
    newSize < oldSize := by
  omega

theorem dimensionDrop (b shore cutTypes oldEdges newEdges newOrder : Nat)
    (largeShore : cutTypes + 6 * b ≤ shore + 10)
    (oldDegrees : 3 * shore ≤ 2 * oldEdges + cutTypes)
    (newBound : newEdges + 8 ≤ 5 * b)
    (newOrderCount : newOrder + 1 = 2 * b) :
    newEdges + shore + 2 ≤ oldEdges + newOrder := by
  omega

end BergeFulkersonRound92
