import Lean

namespace BergeFulkersonRound116

def bits (mask : Nat) : List Int :=
  (List.range 4).map (fun i => ((mask / (2^i)) % 2 : Nat))

def signedCoordinates (mask : Nat) : List Int :=
  let boundary := bits mask
  boundary.map (fun b => 2*b+1-boundary.sum)

def checkSpectrum (mask : Nat) : Bool :=
  let coords := signedCoordinates mask
  if (bits mask).sum % 2 == 0 then coords.all (fun a => a == -1 || a == 1)
  else
    coords.all (fun a => a == 0 || a == 2 || a == -2) &&
      (coords.filter (fun a => a != 0)).length == 1

theorem signedCoordinateSpectrum :
    (List.range 16).all checkSpectrum = true := by decide

theorem evenFractionBudget (numerator total : Int)
    (scale : 2*numerator=3*total) (positive : 0<numerator) :
    2≤total ∧ total%2=0 := by omega

theorem twoEvenGroupValues (a b : Int)
    (bounds : 0≤a ∧ a≤2 ∧ 0≤b ∧ b≤2) (degree : 4*a+2*b=6) :
    a=1 ∧ b=1 := by omega

theorem twoOrOneChosen (a b c e f h signs : Int)
    (fractions : a+b+c=3)
    (ledger : (3*e-a)+(3*f-b)+(3*h-c)-3*signs = -6) :
    e+f+h=signs-1 := by omega

theorem axisEndpointContradiction (b a c e : Int)
    (lessThanThree : b≤2) (bounds : 2-b≤a ∧ 2-b≤c ∧ 2-b≤e)
    (degree : a+c+e=3-2*b) : False := by omega

theorem singleOveruseCapacity (s u penalties unused lambdaP lambdaX : Int)
    (positives : 0≤s ∧ 0≤penalties ∧ 0≤unused)
    (violation : u≥1+penalties)
    (estimate : lambdaP≥s+5*u-3*penalties+2*unused)
    (bound : lambdaP≤5)
    (target : lambdaX=2*s+u+unused) :
    lambdaP=5 ∧ lambdaX=1 := by omega

theorem twoCandidatesSameCut
    (s v u a b c d delta p0 p1 x : Int)
    (nonneg : 0≤s ∧ 0≤v ∧ 0≤a ∧ 0≤b ∧ 0≤c ∧ 0≤d)
    (violation : u=a+3*c+2*d+delta) (gap : 1≤delta)
    (p0Formula : 3*p0=s+2*v+5*u-4*a-b-4*c-d)
    (p1Formula : 3*p1=s+2*v+5*u-a+2*b-7*c-4*d)
    (xFormula : 3*x=2*s+v+u+a+b+c+d) (bounded : p1≤5) (onFace : p0=0) :
    p1=5 ∧ x=2 := by omega

theorem threeCycleEdgeCapacity (a b c d : Int)
    (saturation : a=3*b) (present : 0<a)
    (usable : a≤2*c) (otherNonneg : 0≤d) :
    2≤c ∧ 2≤c+d := by omega

theorem noTwoLargeEdges (first second remainder : Int)
    (bothNeedTwo : 2≤first ∧ 2≤second) (nonneg : 0≤remainder)
    (degree : first+second+remainder=3) : False := by omega

theorem halfShiftSaturation (basePlus baseMinus pPlus pMinus : Int)
    (plusNonneg : 0≤basePlus) (minusBound : baseMinus≤3)
    (fits : pPlus≤1 ∧ 0≤pMinus)
    (plus : pPlus=basePlus+1) (minus : pMinus=baseMinus-3) :
    pPlus=1 ∧ pMinus=0 := by omega

theorem pairedRepair (a b c d shift : Int) :
    (1-shift)*a-shift*b+(2+shift)*c+(1+shift)*d =
    shift*(c+d-b)+(shift-1)*(c+d-a)+(3-shift)*c+(2-shift)*d := by
  simp only [Int.mul_add, Int.mul_sub, Int.add_mul, Int.sub_mul, Int.one_mul]
  omega

end BergeFulkersonRound116
