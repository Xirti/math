import Lean

namespace BergeFulkersonRound80

abbrev Edge := Nat × Nat

def edge (u v : Nat) : Edge := (min u v, max u v)

def petersen : List Edge :=
  (List.range 5).flatMap fun i =>
    [edge i ((i+1)%5), edge i (5+i), edge (5+i) (5+(i+2)%5)]

def matchings : List Nat → List Edge → List (List Edge)
  | [], _ => [[]]
  | a::tail, edges =>
      (tail.filter fun b => edges.contains (edge a b)).flatMap fun b =>
        (matchings (tail.filter fun c => c != b) edges).map fun m => edge a b :: m
termination_by nodes _ => nodes.length
decreasing_by
  simp_wf
  exact Nat.lt_succ_of_le (List.length_filter_le ..)

def petersenMatchings : List (List Edge) := matchings (List.range 10) petersen

theorem petersenHole :
    petersenMatchings.length = 6 ∧
    (petersen.all fun e => (petersenMatchings.filter fun m => m.contains e).length == 2) =
      true ∧
    (petersenMatchings.all fun m => petersenMatchings.all fun n => m.any n.contains) =
      true := by
  native_decide

theorem independentExceptionalEdges :
    petersen.contains (0,1) = true ∧ petersen.contains (7,9) = true ∧
    (petersenMatchings.any fun m => m.contains (0,1) && m.contains (7,9)) = false := by
  native_decide

def simpleCycle : List Nat → Bool
  | [] => false
  | a::tail =>
      let nodes := a::tail
      nodes.Nodup && ((nodes.zip (tail ++ [a])).all fun (u,v) => petersen.contains (edge u v))

theorem noTriangles :
    ((List.range 10).any fun a =>
      (List.range 10).any fun b => (List.range 10).any fun c => simpleCycle [a,b,c]) =
      false := by
  native_decide

def subdivide (m : List Edge) : List Edge :=
  if m.contains (0,1) then
    (m.filter fun e => e != (0,1)) ++ [(0,10),(1,11)]
  else
    m ++ [(10,11)]

def subdividedEdges : List Edge :=
  (petersen.filter fun e => e != (0,1)) ++ [(0,10),(1,11),(10,11)]

def incident (v : Nat) (e : Edge) : Bool := e.1 == v || e.2 == v

theorem subdividedDoubleCover :
    ((petersenMatchings.map subdivide).all fun m =>
      m.all subdividedEdges.contains &&
        (List.range 12).all fun v => (m.filter (incident v)).length == 1) = true ∧
    (subdividedEdges.all fun e =>
      ((petersenMatchings.map subdivide).filter fun m => m.contains e).length ==
        (if e == (10,11) then 4 else 2)) = true := by
  native_decide

def localRim : List Edge :=
  [(11,12),(12,13),(13,46),(46,47),(14,47),(14,15),(15,48),
   (48,49),(16,49),(16,17),(11,17)]

def localResidualSupport : List Edge :=
  localRim ++ [(13,58),(14,58),(15,58),(16,58),(46,49)]

def localExceptionSlot : List Edge :=
  [(46,49),(14,47),(15,48),(16,58),(11,17),(12,13)]

theorem localExceptionSlotChecked :
    localExceptionSlot.contains (46,49) = true ∧
    localExceptionSlot.all localResidualSupport.contains = true ∧
    ([11,12,13,14,15,16,17,46,47,48,49,58].all fun v =>
      (localExceptionSlot.filter (incident v)).length == 1) = true := by
  native_decide

theorem oddScaleMonotone (linear parity oldScale newScale : Nat)
    (fits : parity ≤ oldScale * linear) (larger : oldScale ≤ newScale) :
    parity ≤ newScale * linear :=
  Nat.le_trans fits (Nat.mul_le_mul_right linear larger)

theorem positiveLinearBound (linear parity n : Nat)
    (positive : 0 < linear) (bounded : parity ≤ n) :
    parity ≤ n * linear := by
  have unit : 1 ≤ linear := by omega
  have scaled : n * 1 ≤ n * linear := Nat.mul_le_mul_left n unit
  exact Nat.le_trans bounded (by simpa using scaled)

end BergeFulkersonRound80
