import Lean

namespace BergeFulkersonRound105

/-- The link of a fixed anchor in an odd cyclic order, after numbering the
    other elements consecutively starting just after the anchor. -/
def link (a b : Nat) : Prop :=
  (a < b ∧ a % 2 = 1 ∧ b % 2 = 0) ∨ (b < a ∧ b % 2 = 1 ∧ a % 2 = 0)

def paired (a b : Nat) : Prop :=
  (b = a+1 ∧ a % 2 = 1) ∨ (a = b+1 ∧ b % 2 = 1)

theorem pairedLink (a b : Nat) (h : paired a b) : link a b := by
  unfold paired at h
  unfold link
  omega

theorem twoPairsCross (x a y b : Nat) (xa : paired x a) (yb : paired y b)
    (nonedge : ¬ link x y) :
    link x b ∨ link a y ∨ link a b := by
  unfold paired at xa yb
  unfold link at nonedge ⊢
  rcases xa with hx | hx <;> rcases yb with hy | hy <;> omega

/-- Choose x,y as the extreme pair in order one and a,b as their respective
    canonical partners in order two. Absence of a common link edge forces the
    alternating order x,b,a,y in order one. The order-two pairs already alternate. -/
theorem commonFive (h : Nat) (p q : α → Nat) (x y a b : α)
    (first : p x = 1) (last : p y = 2*h) (hpos : 0 < h)
    (ran : ∀ v, 1 ≤ p v ∧ p v ≤ 2*h)
    (xa : paired (q x) (q a)) (yb : paired (q y) (q b))
    (disjoint : ∀ u v, link (p u) (p v) → ¬ link (q u) (q v)) :
    p x < p b ∧ p b < p a ∧ p a < p y ∧ p b % 2 = 0 ∧ p a % 2 = 1 := by
  have noXY := disjoint x y (by unfold link; omega)
  have noXA : ¬ link (p x) (p a) := fun h => disjoint x a h (pairedLink _ _ xa)
  have noYB : ¬ link (p y) (p b) := fun h => disjoint y b h (pairedLink _ _ yb)
  have aRange := ran a
  have bRange := ran b
  unfold link at noXA noYB
  have aOdd : p a % 2 = 1 := by omega
  have bEven : p b % 2 = 0 := by omega
  have noXB := disjoint x b (by unfold link; omega)
  have noAY := disjoint a y (by unfold link; omega)
  have ab := twoPairsCross (q x) (q a) (q y) (q b) xa yb noXY
  have abLink : link (q a) (q b) := by
    rcases ab with hxb | hay | hab
    · exact False.elim (noXB hxb)
    · exact False.elim (noAY hay)
    · exact hab
  have noAB : ¬ link (p a) (p b) := fun h => disjoint a b h abLink
  unfold link at noAB
  omega

/-- A binary coordinate changes by a sign for each independently exposed
    vertex. If all single exposures stay binary, either there is at most one
    exposure or exposing a set of size at least three leaves the binary range. -/
theorem threeShifts (base one total count : Int)
    (direction : one = 1 ∨ one = -1)
    (single : 0 ≤ base+one ∧ base+one ≤ 1)
    (all : 0 ≤ total ∧ total ≤ 1) (sum : total = base+count*one) :
    count ≤ 2 := by
  rcases direction with e | e
  · rw [e, Int.mul_one] at sum
    omega
  · rw [e, Int.mul_neg, Int.mul_one] at sum
    omega

theorem fiveRows (r : Int) : 1 + 5 + 2 * (r+2-5) = 2*r := by omega

theorem tripleRows (r : Int) : 1 + (r+2-3) = r := by omega

private abbrev Edge := Nat × Nat
private def theta : List Edge := [(0,5),(1,5),(4,5),(2,6),(3,6),(4,6),(0,2),(1,3)]

private def rows : List (List Edge × List Nat) :=
  [([(0,5),(3,6)], [1,2,4]),
   ([(1,3),(4,5),(2,6)], [0]),
   ([(0,2),(4,6),(1,5)], [3])]

private def allThetaEdgesOnce : Bool :=
  let used := rows.flatMap Prod.fst
  (used ++ theta).all (fun e => used.count e == theta.count e) &&
  (List.range 5).all (fun j => (rows.flatMap Prod.snd).count j == 1) &&
  rows.all (fun (edges, ports) => (List.range 7).all (fun x =>
    (edges.filter (fun (u,v) => x == u || x == v)).length + ports.count x == 1))

private def forcedTriple : Bool :=
  let interior := [0,2,5,6]
  let es := theta.filter (fun (u,v) => interior.contains u && interior.contains v)
  let pairs := es.flatMap (fun a => es.filterMap (fun b =>
    if a.1 < b.1 && a.1 != b.2 && a.2 != b.1 && a.2 != b.2 then some (a,b) else none))
  pairs == [((0,5),(2,6))]

theorem doubleThetaCertificate : allThetaEdgesOnce = true ∧ forcedTriple = true := by
  native_decide

theorem cappedWitnessFails (j : Int) : 2*j < 2*(3+j)-2 := by omega

end BergeFulkersonRound105
