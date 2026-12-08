import Lean

namespace BergeFulkersonRound107

/-- The eight-type and seven-type private cuts constrain the number of
    exact one-third coefficients via the low-degree complement. -/
theorem eightTypes (r strong weak missed exact : Int)
    (types : strong+weak=8) (original : 2*strong+weak=r+4)
    (missedBound : missed≤1) (supply : weak-missed≤exact) :
    12-r-1≤exact := by omega

theorem sevenTypes (r strong weak w exact : Int)
    (types : strong+weak=6) (original : 2*strong+weak+w=r+4)
    (supply : weak≤exact) :
    12-r-4+w≤exact ∧ strong=r-2-w := by omega

theorem twoDegreeContradiction (r big exact off strong : Int)
    (rows : big+exact+off=r+6) (remainder : exact=12-r-2)
    (nonintegralRows : 4≤off) (strongCount : strong=r-4)
    (bigSupport : 1+2*strong≤big) : False := by omega

/-- Excluding two-vertex components, the count of unit edges of a four-regular
    weighted graph is bounded by its order and bicircular nullity. -/
theorem localUnitBound (degree units : Int)
    (domain : 2≤degree ∧ degree≤4) (bound : units≤degree)
    (degreeTwo : degree=2 → units≤1) (degreeThree : degree=3 → units≤2) :
    2*units ≤ 2+3*(degree-2) := by
  have h : degree=2 ∨ degree=3 ∨ degree=4 := by omega
  rcases h with h | h | h
  · have hu := degreeTwo h
    omega
  · have hu := degreeThree h
    omega
  · omega

theorem cutContradiction (n surplus units a : Int)
    (order : n≤30) (pseudoforest : surplus≤1)
    (unitBound : 2*units≤n+3*surplus) (big : 13≤a)
    (witnessCount : 4*a≤3*units) : False := by omega

theorem cuttingDegreeNine (capacity slack active bad : Int)
    (total : capacity=9+slack) (slackCap : slack≤5) (slackEven : slack%2=0)
    (badNonneg : 0≤bad) (split : capacity=active+bad)
    (minCross : 12≤active) (crossParity : active%2=0) :
    capacity=13 ∧ active=12 ∧ bad=1 := by omega

/-- After quantization the cut and edge counts for all four integer vectors
    follow from one equation, without any positivity assumption on Z. -/
theorem signedRemainder (x a l y z : Int) (coefficients : 3*x=2*a+l)
    (zDef : 2*z=x-l) (yDef : y=a+l-x) :
    a=l+3*z ∧ x=l+2*z ∧ y=l+z ∧ 2*x=a+y := by omega

theorem noNegativeTwo (x l z : Int) (onSupport : 1≤x)
    (smallRows : 0≤l ∧ l≤2) (balance : 2*z=x-l) : 0≤z := by omega

theorem uniqueNegativeType (x l a z : Int) (onSupport : 1≤x)
    (smallRows : 0≤l ∧ l≤3) (balance : 2*z=x-l)
    (big : a=l+3*z) (neg : z<0) : x=1 ∧ l=3 ∧ a=0 ∧ z= -1 := by omega

private abbrev Edge := Nat × Nat

private def edge (u v : Nat) : Edge := (min u v, max u v)

private def pathMatching (shore label : Nat) : List Edge :=
  (List.range 3).map fun j =>
    edge (shore + ((label+1+2*j)%7)) (shore + ((label+2+2*j)%7))

private def spoke (label : Nat) : Edge := (label,label+7)
private def allSpokes : List Edge := (List.range 7).map spoke
private def phase (first : Bool) : List Edge :=
  if first then [(14,15),(16,17)] else [(14,17),(15,16)]

private def oneSpoke (label : Nat) (first : Bool) : List Edge :=
  [spoke label] ++ pathMatching 0 label ++ pathMatching 7 label ++ phase first

-- Coefficients are in units of one sixth.
private def weightedRows : List (Nat × List Edge) :=
  [(4, allSpokes ++ phase true),
   (1,oneSpoke 0 true), (1,oneSpoke 0 false),
   (1,oneSpoke 1 true), (1,oneSpoke 1 false)] ++
  ((List.range 5).map fun i => (2,oneSpoke (i+2) false))

private def support : List Edge := allSpokes ++
  ((List.range 7).map fun i => edge i ((i+1)%7)) ++
  ((List.range 7).map fun i => edge (i+7) (((i+1)%7)+7)) ++
  phase true ++ phase false

private def dSevenCheck : Bool :=
  weightedRows.length == 10 &&
  (weightedRows.map Prod.snd).eraseDups.length == 10 &&
  (weightedRows.map Prod.fst).sum == 18 &&
  weightedRows.all (fun (_,row) =>
    row.all support.contains && (List.range 18).all (fun v =>
      (row.filter (fun (u,w) => u == v || w == v)).length == 1)) &&
  support.all (fun e =>
    (weightedRows.foldl (fun acc (c,row) => acc+c*(row.count e)) 0) ==
      (if (phase false).contains e then 12 else 6)) &&
  (weightedRows.map (fun (_, row) => (row.filter allSpokes.contains).length)) ==
    [7,1,1,1,1,1,1,1,1,1]

theorem dSevenFiniteWitness : dSevenCheck = true := by native_decide

end BergeFulkersonRound107
