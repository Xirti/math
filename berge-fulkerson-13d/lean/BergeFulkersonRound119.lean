import Lean

namespace BergeFulkersonRound119

theorem pairedCutCapacity (a b l0 l1 l2 l3 l4 deltaU deltaW : Int)
    (nonneg : 0 ≤ b ∧ 0 ≤ l0 ∧ 0 ≤ l1 ∧ 0 ≤ l2)
    (first : 3*deltaW = l3-a-2*b-2*l0-4*l1-2*l2-l4)
    (second : 3*deltaU = 2*l3-2*a-b-4*l0-5*l1-l2-2*l4)
    (physical : l3 ≤ a+l4+3-deltaU) : deltaW ≤ 0 := by
  have amplify : 2*deltaW ≤ deltaU := by omega
  have difference : 3*deltaW ≤ l3-a-l4 := by omega
  omega

theorem saturatedEdgeCapacity (a b c n0 n1 n2 n3 n4 n5 x u : Int)
    (big : 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c)
    (small : 0 ≤ n0 ∧ n0 ≤ 1 ∧ 0 ≤ n1 ∧ n1 ≤ 1 ∧ 0 ≤ n2 ∧ n2 ≤ 1 ∧
      0 ≤ n3 ∧ n3 ≤ 1 ∧ 0 ≤ n4 ∧ n4 ≤ 1 ∧ 0 ≤ n5 ∧ n5 ≤ 1)
    (weight : 1 ≤ x) (matching : 0 ≤ u ∧ u ≤ 1)
    (weighted : 3*x=2*(a+b+c)+n0+n1+n2+n3+n4+n5)
    (formula : 3*u=b+2*c-3*n0-4*n1+3*n3-n4+n5) : n3 ≤ a+n4+x-u := by
  by_cases residual : 1 ≤ a+n4+x-u
  · have upper := small.2.2.2.2.2.2.2.1
    omega
  have boundary : a=0 ∧ n4=0 ∧ x=1 ∧ u=1 := by
    clear weighted formula
    omega
  obtain ⟨az, n4z, xone, uone⟩ := boundary
  subst az
  subst n4z
  subst xone
  subst uone
  by_cases n3z : n3=0
  · omega
  have n3one : n3=1 := by
    clear weighted formula
    omega
  subst n3one
  have totals : 2*(b+c)+n0+n1+n2+n5=2 := by omega
  have balance : b+2*c-3*n0-4*n1+n5=0 := by omega
  clear weighted formula
  have pair : b+c=0 ∨ b+c=1 := by omega
  rcases pair with none | chosen
  · have others : n0=0 ∧ n1=0 ∧ n5=0 := by omega
    omega
  · have others : n0=0 ∧ n1=0 ∧ n5=0 := by omega
    omega

theorem twinExtremeRepair (plusBase minusBase shift : Int)
    (plusLower : -1 ≤ plusBase) (minusUpper : minusBase ≤ 2)
    (plusFeasible : plusBase+shift ≤ 1) (minusFeasible : 0 ≤ minusBase-shift)
    (extreme : 2 ≤ shift) :
    shift=2 ∧ plusBase+shift=1 ∧ minusBase-shift=0 := by omega

end BergeFulkersonRound119
