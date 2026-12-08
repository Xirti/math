import Lean

namespace BergeFulkersonRound121

theorem lightEdgesAtVertex (supportSize lightCount : Int)
    (minimum : 3 ≤ supportSize) (count : lightCount ≤ supportSize)
    (cubic : supportSize = 3 → lightCount ≤ 2) :
    lightCount ≤ 2*(supportSize-2) := by
  by_cases h : supportSize = 3
  · have bound := cubic h
    omega
  · omega

theorem residualLossAtMediumEdge (supportSize units weight degree : Int)
    (minimum : 3 ≤ supportSize) (nonunit : units ≤ supportSize-1)
    (medium : 2 ≤ weight ∧ weight ≤ degree-3)
    (cubicWithTwoUnits : supportSize=3 → units=2 → degree=weight+2) :
    1 ≤ 2*(supportSize-2)-units := by
  by_cases h : supportSize=3
  · by_cases u : units=2
    · have bad := cubicWithTwoUnits h u
      omega
    · omega
  · omega

theorem threeQuarterUnitCapacity (r : Int) (bounds : 5≤r ∧ r≤11) :
    4*(r+6) < (r-2)*(21-r) := by
  have positive : 0 ≤ (r-5)*(14-r) := Int.mul_nonneg (by omega) (by omega)
  simp only [Int.mul_add, Int.mul_sub, Int.add_mul, Int.sub_mul] at positive ⊢
  omega

theorem remainderFiveUnitCapacity (r : Int) (bounds : 5≤r ∧ r≤10) :
    6*(r+6) < (2*r-5)*(27-2*r) := by
  have values : r=5 ∨ r=6 ∨ r=7 ∨ r=8 ∨ r=9 ∨ r=10 := by omega
  rcases values with h | h | h | h | h | h <;> subst h <;> decide

theorem remainderSixMiddleUnitCapacity (r : Int) (bounds : 6≤r ∧ r≤9) :
    6*(r+6) < (2*r-6)*(26-2*r) := by
  have values : r=6 ∨ r=7 ∨ r=8 ∨ r=9 := by omega
  rcases values with h | h | h | h <;> subst h <;> decide

theorem remainderSixDegreeTen (p units extraEdges : Int)
    (centerCount : p≤14) (unitCredit : 6*p + 8*(14-p)≤3*units)
    (extra : p≤2*extraEdges) (capacity : units+extraEdges≤32) : False := by omega

theorem remainderSixDegreeEleven (p units extraEdges : Int)
    (centerCount : p≤16) (unitCredit : 6*p + 7*(16-p)≤3*units)
    (extra : p≤4*extraEdges) (capacity : units+extraEdges≤34) : False := by omega

end BergeFulkersonRound121
