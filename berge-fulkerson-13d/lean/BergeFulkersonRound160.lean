import Lean

namespace BergeFulkersonRound160

theorem deficientCoreHasSevenPorts (r weighted residual ports : Nat)
    (strictCut : r+2 ≤ weighted) (badCut : residual+5 ≤ r)
    (budget : weighted = residual+ports) : 7 ≤ ports := by omega

theorem sharperPortBoundAfterMultiplication (r t weighted residual matching : Nat)
    (capacity : t*r+2*t ≤ weighted) (badCut : residual+3 ≤ t*r)
    (budget : weighted = residual+matching) : 2*t+3 ≤ matching := by omega

theorem nearPrismLargeCut (r h s : Nat) (degree : r = 2*h+1)
    (batch : 3*s+2 ≤ r) : r-s ≤ 4*(h-s) := by omega

theorem nearPrismSingleInterval (r h s length used : Nat)
    (degree : r = 2*h+1) (interval : 1 ≤ length)
    (usage : used ≤ s+length-1) : r-s ≤ 2*h+length-used := by omega

def insertions (x : Nat) : List Nat → List (List Nat)
  | [] => [[x]]
  | y :: ys => (x :: y :: ys) :: (insertions x ys).map (y :: ·)

def orders : List Nat → List (List Nat)
  | [] => [[]]
  | x :: xs => (orders xs).flatMap (insertions x)

def oddGaps (order : List Nat) (mask : Nat) : Bool :=
  match (order.zipIdx.filter fun (label,_) => mask.testBit label).map Prod.snd with
  | [a,b,c] => (b-a)%2 == 1 && (c-b)%2 == 1 && (a+7-c)%2 == 1
  | _ => false

theorem twoSevenCyclesShareATriple :
    ((orders [1,2,3,4,5,6]).all fun second =>
      (List.range 128).any fun mask => oddGaps (List.range 7) mask &&
        oddGaps (0 :: second) mask) = true := by
  native_decide

abbrev Edge := Nat × Nat

def edge (u v : Nat) : Edge := (min u v, max u v)

def peter : List Edge :=
  (List.range 5).flatMap fun i =>
    [edge i ((i+1)%5), edge (i+5) (((i+2)%5)+5), edge i (i+5)]

def plusRows : List (List Edge) :=
  [[(0,1),(2,3),(4,9),(5,7),(6,8)],
   [(0,5),(1,2),(3,4),(6,8),(7,9)],
   [(0,4),(1,6),(2,3),(5,8),(7,9)]]

def minusRows : List (List Edge) :=
  [[(0,1),(2,7),(3,4),(5,8),(6,9)],
   [(0,4),(1,2),(3,8),(5,7),(6,9)],
   [(0,5),(1,6),(2,7),(3,8),(4,9)]]

def allPorts : List Edge := [(0,1),(0,4),(0,5)]
def positiveTriple := allPorts ++ [(2,3),(6,8),(7,9)]
def negativeTriple := allPorts ++ [(2,7),(3,8),(6,9)]

def countEdges (rows : List (List Edge)) (e : Edge) : Nat :=
  (rows.filter fun row => row.contains e).length

theorem sixSingleStatesUseLegalEdges :
    ((plusRows ++ minusRows).all fun row => row.all peter.contains &&
      (List.range 10).all fun v =>
        (row.filter fun e => e.1 == v || e.2 == v).length == 1) = true := by
  decide

theorem triplePhaseExchange :
    (peter.all fun e =>
      2 * countEdges [positiveTriple] e + countEdges minusRows e ==
      2 * countEdges [negativeTriple] e + countEdges plusRows e) = true := by
  decide

theorem singlePortUseSurvivesPhaseExchange :
    (allPorts.all fun e => countEdges plusRows e == 1 && countEdges minusRows e == 1) = true := by
  decide

theorem oddMinimumCutCannotSplitBothInteriors (r a b : Nat)
    (odd : r%2 = 1) (left : r ≤ 2*a) (right : r ≤ 2*b) : r < a+b := by omega

end BergeFulkersonRound160
