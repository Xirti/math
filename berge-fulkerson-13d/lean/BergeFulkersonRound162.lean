import Lean

namespace BergeFulkersonRound162

def bit (u : Bool) : Int := if u then 1 else 0
def cut (u v : Bool) : Int := bit (u != v)
def move (u flag : Bool) : Bool := if flag then !u else u

def compensation (u v left right : Bool) : Bool :=
  (left && right) || ((left != right) && (u != v))

theorem externalEdgeRounding (u v left right : Bool) :
    cut u v - cut (move u left) (move v right) =
      -(bit left + bit right) + 2 * bit (compensation u v left right) := by
  cases u <;> cases v <;> cases left <;> cases right <;> decide

structure CutEdge where
  leftSide : Bool
  rightSide : Bool
  leftMoves : Bool
  rightMoves : Bool
  sameBlock : Bool

def CutEdge.before (e : CutEdge) : Int := cut e.leftSide e.rightSide

def CutEdge.after (e : CutEdge) : Int :=
  cut (move e.leftSide e.leftMoves) (move e.rightSide e.rightMoves)

def CutEdge.margin (e : CutEdge) : Int :=
  if e.sameBlock then e.before else -(bit e.leftMoves + bit e.rightMoves)

def CutEdge.payment (e : CutEdge) : Int :=
  if e.sameBlock then 0 else bit (compensation e.leftSide e.rightSide e.leftMoves e.rightMoves)

theorem roundingSum (edges : List CutEdge)
    (aligned : ∀ e ∈ edges, e.sameBlock = true → e.after = 0) :
    (edges.map CutEdge.before).sum - (edges.map CutEdge.after).sum =
      (edges.map CutEdge.margin).sum + 2 * (edges.map CutEdge.payment).sum := by
  induction edges with
  | nil => rfl
  | cons e rest ih =>
    have localContribution : e.before - e.after = e.margin + 2 * e.payment := by
      cases h : e.sameBlock
      · simpa [CutEdge.before, CutEdge.after, CutEdge.margin, CutEdge.payment, h] using
          externalEdgeRounding e.leftSide e.rightSide e.leftMoves e.rightMoves
      · have ha := aligned e (by simp) h
        simp [CutEdge.margin, CutEdge.payment, h, ha]
    have restContribution := ih (by
      intro f hf
      exact aligned f (List.mem_cons_of_mem e hf))
    simp only [List.map_cons, List.sum_cons]
    omega

theorem roundedBound (threshold rounded margins compensation : Int)
    (h : threshold ≤ rounded) (hm : 0 ≤ margins) (hc : 0 ≤ compensation) :
    threshold ≤ rounded + margins + 2 * compensation := by omega

theorem evenLossBound (old new blue loss : Nat)
    (removed : old ≤ new + blue) (deficit : old = new + 2 * loss) :
    2 * loss ≤ 2 * (blue / 2) := by omega

abbrev Edge := Nat × Nat

def edge (u v : Nat) : Edge := (min u v, max u v)

def cycle (vs : List Nat) : List Edge :=
  (vs.zip (vs.drop 1 ++ vs.take 1)).map fun (u,v) => edge u v

def supportA := List.range 17
def supportB := (List.range 11).map (17 + ·)
def blueFactor := cycle supportA ++ cycle supportB
def oldLinks : List Edge := [(4,5),(8,9),(12,13),(0,16),(17,18)]
def chords : List Edge := [(4,9),(0,12),(5,16)]
def tradeSpokes : List Edge := [(8,17),(13,18)]
def keptSpokes : List Edge := [1,2,3,6,7,10,11,14,15].zip ((List.range 9).map (19 + ·))
def redFactor := blueFactor ++ chords ++ tradeSpokes ++ keptSpokes
def changedBlueFactor := (blueFactor.filter fun e => !oldLinks.contains e) ++ chords ++ tradeSpokes
def changedRedFactor := blueFactor ++ keptSpokes ++ oldLinks

def changedEvenBlocks := [0,1,2,3,4,9,10,11,12]
def changedOtherBlocks := [13,14,15,16,5,6,7,8,17,27,26,25,24,23,22,21,20,19,18]
def blueBefore := blueFactor ++ changedBlueFactor
def blueAfter := changedBlueFactor ++ changedBlueFactor

def deg (es : List Edge) (v : Nat) : Nat :=
  (es.filter fun (x,y) => x == v || y == v).length

def sameEdges (es fs : List Edge) : Bool :=
  (es ++ fs).all fun e => (es.filter (· == e)).length == (fs.filter (· == e)).length

def cutSize (es : List Edge) (shore : List Nat) : Nat :=
  (es.filter fun (u,v) => shore.contains u != shore.contains v).length

theorem actualExchange :
    (sameEdges changedBlueFactor (cycle changedEvenBlocks ++ cycle changedOtherBlocks) = true) ∧
    (sameEdges (blueBefore ++ redFactor) (blueAfter ++ changedRedFactor) = true) ∧
    ((List.range 28).all fun v => deg redFactor v == 3 && deg changedRedFactor v == 3 &&
      deg blueBefore v == 4 && deg blueAfter v == 4) = true := by native_decide

theorem actualOddCutChanges :
    cutSize blueBefore supportA = 2 ∧ cutSize blueAfter supportA = 4 ∧
    cutSize blueBefore changedEvenBlocks = 4 ∧ cutSize blueAfter changedEvenBlocks = 0 ∧
    cutSize redFactor supportA = 11 ∧ cutSize changedRedFactor supportA = 9 := by native_decide

def circularIntervals (vs : List Nat) : List (List Nat) :=
  (List.range vs.length).flatMap fun start =>
    (List.range vs.length).map fun len => ((vs ++ vs).drop start).take len

theorem noNontrivialThreeCutInOneRim :
    (((circularIntervals supportA ++ circularIntervals supportB).filter fun s =>
        2 ≤ s.length).all fun s => 3 < cutSize redFactor s) = true := by native_decide

theorem strictBlossomOdd (r j outside inside : Nat)
    (inner : 2 ≤ j ∧ j + 2 ≤ r) (cut : r ≤ outside + inside) :
    2 * r ≤ j * outside + (r - j) * inside := by
  have hx : 2 * outside ≤ j * outside := Nat.mul_le_mul_right outside inner.1
  have hy : 2 * inside ≤ (r - j) * inside := Nat.mul_le_mul_right inside (by omega)
  omega

end BergeFulkersonRound162
