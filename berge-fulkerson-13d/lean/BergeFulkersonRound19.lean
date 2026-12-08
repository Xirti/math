import Lean

namespace BergeFulkerson.Round19

theorem paired_cut_loss (cut degree ports pairs : Nat)
    (enoughSlack : degree + 2 * (ports / 2) ≤ cut)
    (pairsUsePorts : 2 * pairs ≤ ports) :
    degree ≤ cut - 2 * pairs := by
  omega

theorem remaining_slots (degree ports copies : Nat) :
    copies * degree - copies * ports = copies * (degree - ports) :=
  (Nat.mul_sub_left_distrib copies degree ports).symm

theorem identical_pools_fail (types copies : Nat)
    (nonemptyTypes : 0 < types) (positiveCopies : 0 < copies) :
    copies * (types - 1) < copies * types := by
  exact Nat.mul_lt_mul_of_pos_left (by omega) positiveCopies

theorem unsafe_cut (degree slack crossings : Int) (oddCrossings : crossings % 2 = 1) :
    2 * (degree + 2 * slack) - crossings < 2 * degree - 1 ↔
      4 * slack + 3 ≤ crossings := by
  omega

theorem unsafe_small_degree (degree slack crossings : Int)
    (smallDegree : degree ≤ 5) (positiveSlack : 0 < slack)
    (withinCut : crossings ≤ degree + 2 * slack)
    (tooManyCrossings : 4 * slack + 3 ≤ crossings) :
    degree = 5 ∧ slack = 1 ∧ crossings = 7 := by
  omega

theorem support_threshold (degree : Int) :
    degree * (2 * degree - 4) - (degree - 3) * (2 * degree + 2) = 6 := by
  simp only [Int.sub_mul, Int.mul_sub, Int.mul_add, Int.mul_comm degree 2, Int.mul_assoc]
  omega

theorem dense_shore_bounds (degree slack order : Nat)
    (enoughVertices : degree + 2 * slack ≤ order)
    (dense : order + 2 * slack + 3 ≤ 2 * degree) :
    order - (2 * slack + 1) ≤ 2 * (degree - 2 * slack - 2) ∧
      order + 1 ≤ 2 * (degree - 1) := by
  omega

private def nonedge (complement : List (Nat × Nat)) (x y : Nat) : Bool :=
  x == y || complement.contains (x, y) || complement.contains (y, x)

private def extendsTriple (complement : List (Nat × Nat)) (x y z : Nat) : Bool :=
  match (List.range 7).filter (fun a => a != x && a != y && a != z) with
  | [a, b, c, d] =>
      (!nonedge complement a b && !nonedge complement c d) ||
      (!nonedge complement a c && !nonedge complement b d) ||
      (!nonedge complement a d && !nonedge complement b c)
  | _ => false

private def badTripleCount (complement : List (Nat × Nat)) : Nat :=
  let vertices := List.range 7
  let triples := vertices.flatMap fun x =>
    vertices.flatMap fun y =>
      (vertices.filter fun z => x < y && y < z).map fun z => (x, y, z)
  (triples.filter fun (x, y, z) => !extendsTriple complement x y z).length

theorem seven_vertex_bad_triples :
    badTripleCount [(0,1),(1,2),(2,3),(3,4),(4,5),(5,6),(6,0)] = 0 ∧
    badTripleCount [(0,1),(1,2),(2,0),(3,4),(4,5),(5,6),(6,3)] = 4 := by
  native_decide

end BergeFulkerson.Round19
