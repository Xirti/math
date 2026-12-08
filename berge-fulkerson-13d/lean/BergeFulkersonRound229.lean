import Lean

namespace BergeFulkerson.Round229

theorem oddPathEndpoints (a b c d u v w : Int)
    (hu : a + b = u) (hv : b + c = v) (hw : c + d = w) :
    a + d = u - v + w := by
  omega

theorem conflictingLabelPortBudget (width heavy light u1 u2 u3 : Nat)
    (hw : width = 7) (hh : heavy = 2) (hl : light = 1)
    (h1 : 1 ≤ u1) (h2 : 1 ≤ u2) (h3 : 1 ≤ u3)
    (hs : heavy + light + u1 + u2 + u3 = width) :
    (u1 = 2 ∧ u2 = 1 ∧ u3 = 1) ∨
    (u1 = 1 ∧ u2 = 2 ∧ u3 = 1) ∨
    (u1 = 1 ∧ u2 = 1 ∧ u3 = 2) := by
  omega

theorem threeOddModePairs (a b c total : Nat)
    (ha : a ≤ 2) (hb : b ≤ 2) (hc : c ≤ 2)
    (pa : a % 2 = 1) (pb : b % 2 = 1) (pc : c % 2 = 1)
    (ht : total = a + b + c) : total = 3 := by
  omega

theorem halfRowFamiliesOpposite (a b c : Int)
    (h : a + b + 2 * c = 1) :
    (a % 2 = 0 ∧ b % 2 = 1) ∨ (a % 2 = 1 ∧ b % 2 = 0) := by
  omega

def petersenEdges : List (Nat × Nat) :=
  [(0,1),(1,2),(2,3),(3,4),(4,0),
   (0,5),(1,6),(2,7),(3,8),(4,9),(5,7),(7,9),(9,6),(6,8),(8,5)]

def nonneighborsOfZero : List Nat := [2,3,6,7,8,9]

theorem zeroDeletedCoreCycle :
    petersenEdges.filter
        (fun (u,v) => nonneighborsOfZero.contains u && nonneighborsOfZero.contains v) =
      [(2,3),(2,7),(3,8),(7,9),(9,6),(6,8)] := by
  native_decide

end BergeFulkerson.Round229
