import Lean

namespace BergeFulkerson.Round36

theorem threeTerminalSlotCounts
    (r q a₁ a₂ a₃ k s₁ s₂ s₃ triple : Int)
    (cutBudget : a₁ + a₂ + a₃ = r + 2 * q)
    (slots : s₁ + s₂ + s₃ + triple = k * r)
    (port₁ : s₁ + triple = k * a₁)
    (port₂ : s₂ + triple = k * a₂)
    (port₃ : s₃ + triple = k * a₃) :
    triple = k * q ∧ s₁ = k * a₁ - k * q ∧
      s₂ = k * a₂ - k * q ∧ s₃ = k * a₃ - k * q := by
  have scaled := congrArg (fun z => k * z) cutBudget
  simp only [Int.mul_add] at scaled
  have twice : k * (2 * q) = 2 * (k * q) := by ac_rfl
  rw [twice] at scaled
  omega

theorem positiveBlockedHeightAtMostTwo
    (slack height : Nat) (positive : 0 < slack) (blocked : slack < height)
    (bounded : height ≤ 2) : slack = 1 ∧ height = 2 := by
  omega

theorem twoBagParity
    (between one two s t : Nat)
    (firstPorts : one ≤ 2) (secondPorts : two ≤ 2)
    (firstDegree : between + one = 4 * s + 1)
    (secondDegree : between + two = 4 * t + 1) :
    one = two ∧
      ((one = 0 ∧ between % 4 = 1) ∨
       (one = 1 ∧ between % 4 = 0) ∨
       (one = 2 ∧ between % 4 = 3)) := by
  omega

private abbrev Edge := Nat × Nat

private def vertices : List Nat :=
  [1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]

private def support : List Edge :=
  [(1, 2), (1, 6), (1, 10), (2, 3), (2, 7), (3, 4), (3, 8), (4, 9), (4, 11),
   (6, 8), (6, 9), (7, 9), (7, 15), (8, 16), (10, 11), (10, 14), (11, 12),
   (12, 13), (12, 17), (13, 14), (13, 18), (14, 19), (15, 16), (15, 19),
   (16, 17), (17, 18), (18, 19)]

private def firstShore : List Nat := [10, 11, 12, 13, 14]
private def secondShore : List Nat := [15, 16, 17, 18, 19]

private def frozen : List Edge :=
  [(1, 10), (4, 11), (7, 15), (8, 16), (12, 17), (13, 18), (14, 19), (2, 3), (6, 9)]

private def distinguishes : List Edge :=
  [(12, 17), (7, 15), (8, 16), (10, 11), (13, 14), (18, 19), (1, 2), (3, 4), (6, 9)]

private def coloring : List (List Edge) :=
  [[(1, 2), (3, 4), (6, 8), (7, 9), (10, 14), (11, 12), (13, 18), (15, 19), (16, 17)],
   [(1, 6), (2, 3), (4, 9), (7, 15), (8, 16), (10, 11), (12, 13), (14, 19), (17, 18)],
   [(1, 10), (2, 7), (3, 8), (4, 11), (6, 9), (12, 17), (13, 14), (15, 16), (18, 19)]]

private def degree (edges : List Edge) (v : Nat) : Nat :=
  (edges.filter fun e => e.1 == v || e.2 == v).length

private def perfect (matching : List Edge) : Bool :=
  matching.all support.contains && vertices.all (fun v => degree matching v == 1)

private def crosses (shore : List Nat) (edge : Edge) : Bool :=
  shore.contains edge.1 != shore.contains edge.2

private def projectVertex (v : Nat) : Nat :=
  if firstShore.contains v then 0 else if secondShore.contains v then 5 else v

private def onInnerCycle (edge : Edge) : Bool :=
  let a := projectVertex edge.1
  let b := projectVertex edge.2
  ([(5, 7), (5, 8), (6, 8), (6, 9), (7, 9)] : List Edge).contains (min a b, max a b)

theorem doubleExpansionWitness :
    perfect frozen = true ∧ perfect distinguishes = true ∧
    vertices.all (fun v => degree support v == 3) = true ∧
    (support.filter (crosses firstShore)).length = 5 ∧
    (support.filter (crosses secondShore)).length = 5 ∧
    (frozen.filter (crosses firstShore)).length = 5 ∧
    (frozen.filter (crosses secondShore)).length = 5 ∧
    (distinguishes.filter (crosses firstShore)).length = 1 ∧
    (distinguishes.filter (crosses secondShore)).length = 3 ∧
    (support.filter onInnerCycle).length = 5 ∧ (frozen.filter onInnerCycle).length = 3 ∧
    coloring.all perfect = true ∧ support.all (fun e => coloring.flatten.count e == 1) = true := by
  decide

end BergeFulkerson.Round36
