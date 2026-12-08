import Lean

namespace BergeFulkersonRound104

theorem majorityDefect (r delta a b d : Int) (degree : 3 ≤ r) (major : 1 ≤ delta)
    (ports : 0 ≤ b ∧ 0 ≤ d ∧ a+b=r+2) (balance : r*delta=a-b-2*d) :
    delta=1 ∧ b+d=1 := by
  by_cases two : 2 ≤ delta
  · have lower := Int.mul_le_mul_of_nonneg_left two (show 0 ≤ r by omega)
    omega
  · have one : delta=1 := by omega
    rw [one, Int.mul_one] at balance
    omega

theorem rowArity (l b d : Int) (count : l-b=1+2*d) : l+b=1+2*(b+d) := by omega

theorem proxyDegree (r a b c : Int) (total : a+b+c=r+2) : a+(b-1)+(c-1)=r := by omega

theorem proxyOddCut (r d c p group t : Int) (oldCut : t=c+(r+2*d-p)) :
    (r ≤ r+c+p-2*group ↔ r+2*d ≤ t+2*(p-group)) := by omega

theorem tightCutProtection (r t outside : Int) (nonneg : 0 ≤ outside)
    (supported : r+2 ≤ t ∨ (t=r ∧ 1 ≤ outside)) : r+2 ≤ t+2*outside := by omega

theorem tripleCount (k r singles triples : Int) (rows : singles+triples=k*r)
    (ports : singles+3*triples=k*(r+2)) : triples=k := by
  rw [Int.mul_add] at ports
  omega

theorem pivotCut (r h ports : Int) (sharp : ports=h-1) : 2*h+r-2*ports=r+2 := by omega

/-- Ordered independence: starting at the tail, each successive element is
    outside the span of all elements chosen so far. -/
inductive Fresh {α : Type} (span : List α → α → Prop) : List α → Prop where
  | nil : Fresh span []
  | cons {x xs} : (¬span xs x) → Fresh span xs → Fresh span (x::xs)

/-- A flag of closed lower level sets certifies every rainbow selection,
    in any rank, with the representatives listed in decreasing level order. -/
theorem flagSelection {α : Type} (level : α → Nat) (span : List α → α → Prop)
    (flats : ∀ i ys, (∀ y ∈ ys, level y < i) → ∀ x, span ys x → level x < i)
    (xs : List α) (order : xs.Pairwise (fun x y => level y < level x)) : Fresh span xs := by
  induction xs with
  | nil => exact Fresh.nil
  | cons x tail ih =>
    have parts := List.pairwise_cons.mp order
    exact Fresh.cons (fun mem => (Nat.lt_irrefl (level x))
      (flats (level x) tail parts.1 x mem)) (ih parts.2)

private abbrev Edge := Nat × Nat
private abbrev Pool := List Edge
private def edges : Pool := [(0,1),(1,2),(2,3),(3,4),(0,4),(5,7),(7,9),(6,9),(6,8),(5,8),
  (0,5),(1,6),(2,7),(3,8),(4,9)]
private def spokes : Pool := [(0,5),(1,6),(2,7),(3,8),(4,9)]
private def heavy : Pool := [(0,1),(2,3),(4,9),(5,7),(6,8)]
private def matchings (allowed : Pool) : Nat → List Nat → List Pool
  | _, [] => [[]]
  | 0, _ :: _ => []
  | fuel+1, a :: rest => rest.flatMap fun b =>
      if allowed.contains (a,b) then (matchings allowed fuel (rest.erase b)).map ((a,b) :: ·)
      else []

private def petersen : Bool := Id.run do
  let ms := matchings edges 5 (List.range 10)
  return ms.length == 6 && ms.contains heavy && ms.contains spokes &&
    ms.all (fun m => m == spokes || (m.filter spokes.contains).length == 1) &&
    edges.all (fun e => ms.flatten.count e == 2) &&
    (List.range 1024).all (fun mask =>
      let size := ((List.range 10).filter (mask.testBit ·)).length
      !(size==3 || size==5 || size==7) ||
        (edges.filter (fun (i,j) => mask.testBit i != mask.testBit j)).length ≥ 5)

theorem petersenPortCounts : petersen = true := by native_decide

theorem forcedFive (k m z : Int) (count : m*(3+k)+4*z=m*(5+k)) : 2*z=m := by
  rw [Int.mul_add, Int.mul_add] at count
  omega

private def original : Pool := [(0,4),(1,3),(1,4),(2,4),(2,3),(3,5),(2,6),(0,8),
  (0,9),(1,9),(5,6),(6,7),(5,7),(7,8),(8,9)]
private def decomposition : List Pool := [[(3,5),(0,8),(1,9),(2,4),(6,7)],
  [(2,6),(8,9),(0,4),(1,3),(5,7)], [(0,9),(7,8),(1,4),(2,3),(5,6)]]
private def badProxy : Pool := [(0,8),(0,9),(0,9),(1,6),(2,5),(1,2),(1,2),
  (5,6),(6,7),(5,7),(7,8),(8,9)]
private def crosses (vs : List Nat) (e : Edge) := vs.contains e.1 != vs.contains e.2
private def tightExample : Bool :=
  decomposition.all (fun m => (List.range 10).all (fun v =>
    (m.filter (fun e => e.1==v || e.2==v)).length == 1)) &&
  (original++decomposition.flatten).all (fun e => original.count e == decomposition.flatten.count e) &&
  (original.filter (crosses [5,6,7])).length == 3 &&
  (badProxy.filter (crosses [1,2,5,6,7])).length == 1

theorem singletonTestsMissTightShore : tightExample = true := by native_decide

end BergeFulkersonRound104
