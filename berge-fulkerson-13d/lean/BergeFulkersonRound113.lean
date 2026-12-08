import Lean

namespace BergeFulkersonRound113

theorem repeatedRowFlip (p q s t copies chosen g : Int)
    (threshold : q-p < copies)
    (capacities : 0 ≤ s ∧ s ≤ q ∧ 0 ≤ t ∧ t ≤ q)
    (choice : chosen=0 ∨ chosen=1)
    (ifUsed : chosen=1 → copies ≤ t) (ifUnused : chosen=0 → t ≤ q-copies)
    (shiftRange : g=-1 ∨ g=0 ∨ g=1) (identity : s-t=p*g) :
    chosen+g=0 ∨ chosen+g=1 := by
  rcases shiftRange with h | h | h <;> rw [h] at identity ⊢
  all_goals rcases choice with h | h <;> omega

theorem oneOfTwoRemainders (a b : Int)
    (aRange : -1≤a ∧ a≤1) (bRange : -1≤b ∧ b≤1)
    (congruence : (a+b+1)%3=0) :
    (a=0 ∧ b= -1) ∨ (a= -1 ∧ b=0) ∨ (a=1 ∧ b=1) := by omega

theorem threeResidues (i a b : Int)
    (bounds : 0≤i ∧ i<3 ∧ 0≤a ∧ a<3 ∧ 0≤b ∧ b<3)
    (sumZero : (i+a+b)%3=0) :
    (i=a ∧ a=b) ∨ (i≠a ∧ i≠b ∧ a≠b) := by omega

theorem uniformCarrier (k p q hitI hitO : Int)
    (kRange : k=1 ∨ k=2) (i : 0≤hitI ∧ hitI≤1)
    (other : 0≤p ∧ 0≤q ∧ 0≤hitO)
    (degree : 2*k+hitO-hitI=1-p-q) :
    k=1 ∧ hitI=1 ∧ p=0 ∧ q=0 ∧ hitO=0 := by omega

theorem privateNormSign (negativeSide usedNegative : Int)
    (capacity : negativeSide≤4) (usage : usedNegative≤negativeSide)
    (bad : 6≤usedNegative) : False := by omega

theorem twoFaceSmallCoordinates (e f : Int) (bounds : 0≤e ∧ e≤1 ∧ 0≤f ∧ f≤1) :
    2-1-1=0 ∧ 2-(-2)-(-2)=6 ∧
      2-(3*f-1)=3*(1-f) ∧ 2-(3*e-1)=3*(1-e) ∧
      0≤1-f ∧ 0≤1-e ∧ 0≤1+e ∧ 0≤1+f := by omega

abbrev Edge := Nat × Nat

def edge (a b : Nat) : Edge := (min a b, max a b)

def circleEdge (positive : Bool) (i : Nat) : Edge :=
  edge (2*i) (if positive then 2*i+1 else (2*i+7)%8)

def outerRows (positive : Bool) : List (List Edge) :=
  if positive then
    [[(1,3),(2,1),(3,2)], [(0,2),(2,3),(3,0)],
      [(0,1),(1,0),(3,3)], [(0,0),(1,1),(2,2)]]
  else
    [[(1,0),(2,1),(3,2)], [(0,1),(2,2),(3,3)],
      [(0,2),(1,3),(3,0)], [(0,0),(1,1),(2,3)]]

def exampleRow (positive : Bool) (i : Nat) : List Edge :=
  let j := if positive then i else (i+3)%4
  (((List.range 4).filter (· != i)).map (circleEdge positive)) ++
    [edge (2*i) (8+i), edge (2*j+1) (12+j)] ++
    ((outerRows positive)[i]!).map (fun (a,b) => edge (8+a) (12+b))

def examples (positive : Bool) : List (List Edge) :=
  (List.range 4).map (exampleRow positive)

def checkedMatching (row : List Edge) : Bool :=
  row.all (fun (a,b) => a<b && b<16) &&
  (List.range 16).all (fun v => (row.filter (fun (a,b) => a==v || b==v)).length==1)

theorem exampleRowsAreMatchings :
    ((examples true) ++ (examples false)).all checkedMatching = true := by decide

def count (p : Bool) (e : Edge) : Int := ((examples p).filter (·.contains e)).length

theorem exampleDifference :
    (List.range 16).all (fun a => (List.range 16).all (fun b =>
      let e := edge a b
      count true e-count false e ==
        if (List.range 4).any (fun i => circleEdge true i==e) then 3
        else if (List.range 4).any (fun i => circleEdge false i==e) then -3
        else 0)) = true := by decide

theorem noExampleRowFlips :
    ([true,false] : List Bool).all (fun p =>
      (examples p).all (fun row =>
        (List.range 4).any (fun i => !(row.contains (circleEdge p i))))) = true := by decide

end BergeFulkersonRound113
