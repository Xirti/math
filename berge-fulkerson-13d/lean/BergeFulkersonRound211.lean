import Lean

namespace BergeFulkerson.Round211

def selected (size selection : Nat) : List Nat :=
  (List.range size).filter selection.testBit

def fanoLines : List (List Nat) :=
  ((List.range 128).map (fun selection => (selected 7 selection).map (· + 1))).filter
    (fun points => points.length == 3 && points.foldl Nat.xor 0 == 0)

def unionsOfFourFanoLines : List (List Nat) :=
  (((List.range 128).map (selected 7)).filter (·.length == 4)).map fun indices =>
    (List.range 7).map (· + 1) |>.filter fun point =>
      indices.any fun index => (fanoLines[index]?.getD []).contains point

set_option maxRecDepth 4096 in
theorem fourFanoLinesCoverAtLeastSixPoints :
    fanoLines.length = 7 ∧ unionsOfFourFanoLines.length = 35 ∧
      unionsOfFourFanoLines.all (fun points => 6 ≤ points.length) = true := by
  decide

theorem quotientCycleRank (projectionRank boundaryRank quotientRank : Nat)
    (hprojection : 6 ≤ projectionRank ∧ projectionRank ≤ 7)
    (hboundary : boundaryRank ≤ 1) (hvanishes : projectionRank = 6 → boundaryRank = 0)
    (hkernel : projectionRank ≤ quotientRank + boundaryRank) :
    6 ≤ quotientRank := by
  by_cases h : projectionRank = 6
  · have hz := hvanishes h
    omega
  · omega

theorem internalRankSaturates (quotientRank internalRank supportRank : Nat)
    (hquotient : 6 ≤ quotientRank) (hsupport : 4 ≤ supportRank ∧ supportRank ≤ internalRank)
    (hbudget : quotientRank + internalRank = 10) :
    quotientRank = 6 ∧ internalRank = 4 ∧ supportRank = 4 := by
  omega

theorem evenInternalKernelRank (projectionRank fullKernelRank evenKernelRank : Nat)
    (hprojection : 6 ≤ projectionRank ∧ projectionRank ≤ 7)
    (hfull : fullKernelRank + projectionRank = 10)
    (heven : 3 ≤ evenKernelRank ∧ evenKernelRank ≤ fullKernelRank)
    (hodd : projectionRank = 6 → evenKernelRank + 1 ≤ fullKernelRank) :
    evenKernelRank = 3 := by
  by_cases h : projectionRank = 6
  · have ho := hodd h
    omega
  · omega

theorem fourCycleRankCore (vertices edges : Nat)
    (hcubic : 3 * vertices = 2 * edges) (hrank : edges + 1 = vertices + 4) :
    vertices = 6 ∧ edges = 9 := by
  omega

theorem twoDeletionsSaturateLineCycleSpace (deleted remaining : Nat)
    (hdeleted : 2 ≤ deleted) (hline : 2 ≤ remaining) (hrank : remaining + deleted = 4) :
    deleted = 2 ∧ remaining = 2 := by
  omega

theorem oddPathBetweenSelections (length : Nat)
    (hfirstAndLastSelect : (length - 1) % 2 = 0) (hnonempty : 1 ≤ length) :
    length % 2 = 1 := by
  omega

theorem twoSlotBlockSplits (first second : Bool) :
    (first = second) ↔ xor true (xor first second) = true := by
  cases first <;> cases second <;> decide

end BergeFulkerson.Round211
