import Lean

namespace BergeFulkersonRound81

def coefficient : Nat → Nat
  | 0 => 1
  | 1 => 1
  | n+2 => coefficient n + coefficient (n+1)

theorem recurrenceForcesRatio (x : Nat → Nat)
    (start : x 1 = x 0)
    (step : ∀ n, x (n+2) = x n + x (n+1)) :
    ∀ n, x n = coefficient n * x 0 := by
  have pairs : ∀ n,
      x n = coefficient n * x 0 ∧ x (n+1) = coefficient (n+1) * x 0 := by
    intro n
    induction n with
    | zero => simpa [coefficient] using And.intro (rfl : x 0 = x 0) start
    | succ n previous =>
      refine ⟨previous.2, ?_⟩
      rw [show n.succ + 1 = n + 2 by omega, step n, previous.1, previous.2,
        coefficient, Nat.add_mul]
  intro n
  exact (pairs n).1

theorem terminalDivisibility (x : Nat → Nat) (n scale : Nat)
    (start : x 1 = x 0) (step : ∀ j, x (j+2) = x j + x (j+1))
    (finish : x n + x (n+1) = scale) :
    scale = coefficient (n+2) * x 0 := by
  rw [← finish, recurrenceForcesRatio x start step n,
    recurrenceForcesRatio x start step (n+1), coefficient, Nat.add_mul]

theorem smallestObstruction (x y z scale : Nat)
    (start : y = x) (step : z = x + y) (finish : y + z = scale) :
    scale = 3*x := by
  omega

abbrev Literal := Nat × Bool
abbrev Inequality := List Literal × Nat

def inequalities : List Inequality :=
  [([(0,true),(1,false)],1), ([(0,false),(1,true)],1),
   ([(0,true),(1,true),(2,false)],1), ([(0,false),(1,false),(2,true)],2),
   ([(1,true),(2,true)],1), ([(1,false),(2,false)],1)]

def numerator (i : Nat) : Nat := if i == 2 then 2 else 1

def literalUse (literal : Literal) : Nat :=
  if literal.2 then numerator literal.1 else 3 - numerator literal.1

def auxiliarySlots (row : Inequality) : List Nat :=
  row.1.map fun lit => 3 - literalUse lit

def auxiliaryDemands (row : Inequality) : List Nat :=
  let degree := 3 * (row.1.length - row.2)
  (auxiliarySlots row).map fun port => degree - port

def reserveColumns (row : Inequality) : List Nat :=
  let demands := auxiliaryDemands row
  (List.range demands.length).flatMap fun j => List.replicate demands[j]! j

def privateWeight (row : Inequality) (r j : Nat) : Nat :=
  let degree := 3 * (row.1.length - row.2)
  ((((reserveColumns row).drop (r * degree)).take degree).filter fun a => a == j).length

def auxiliaryVerified (row : Inequality) : Bool :=
  let degree := 3 * (row.1.length - row.2)
  let left := List.range (row.1.length - 1)
  let right := List.range row.1.length
  (auxiliarySlots row).sum == degree &&
    (left.all fun r => (right.map (privateWeight row r)).sum == degree) &&
    (right.all fun j =>
      (auxiliarySlots row)[j]! + (left.map fun r => privateWeight row r j).sum == degree)

theorem scaleThreeCertificate :
    (inequalities.all fun row => (row.1.map literalUse).sum == 3 * row.2) = true ∧
    inequalities.all auxiliaryVerified = true := by
  native_decide

theorem smallDenominator :
    coefficient 3 = 3 ∧ coefficient 4 = 5 ∧ coefficient 5 = 8 := by
  decide

end BergeFulkersonRound81
