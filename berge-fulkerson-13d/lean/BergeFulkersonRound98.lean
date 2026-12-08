import Lean

namespace BergeFulkersonRound98

/-- Fractional numerators in one nonempty star group sum to q times its integer mass. -/
theorem numeratorBudget (q first mass : Nat) (rest : List Nat)
    (small : ∀ a ∈ first :: rest, a < q)
    (integral : mass * q = (first :: rest).sum) : mass < rest.length + 1 := by
  have bound (xs : List Nat) (h : ∀ a ∈ xs, a < q) : xs.sum ≤ xs.length * q := by
    induction xs with
    | nil => simp
    | cons a tail ih =>
      have head := h a (by simp)
      have tailBound := ih (fun b hb => h b (by simp [hb]))
      simp only [List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
      omega
  have head := small first (by simp)
  have tail := bound rest (fun a ha => small a (by simp [ha]))
  have strict : mass * q < (rest.length + 1) * q := by
    simp only [List.sum_cons] at integral
    rw [Nat.add_mul, Nat.one_mul]
    omega
  exact (Nat.mul_lt_mul_right (by omega : 0 < q)).mp strict

/-- Pairs give group support size and remaining integer mass, respectively. -/
theorem groupBudget (groups : List (Nat × Nat))
    (small : ∀ g ∈ groups, g.2 < g.1) :
    (groups.map Prod.snd).sum + groups.length ≤ (groups.map Prod.fst).sum := by
  induction groups with
  | nil => simp
  | cons g rest ih =>
    have head := small g (by simp)
    have tail := ih (fun a ha => small a (by simp [ha]))
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    omega

theorem starCompression (D a r b dim : Nat) (budget : r + a ≤ D)
    (positive : b ≤ r) (rank : dim + a ≤ D + b) :
    r ≤ D - a ∧ dim ≤ D - a + b ∧ dim ≤ 2 * (D - a) := by omega

/-- If t=p/q has an integer upper bound, rounding t up preserves it. -/
theorem ceilingBound (p q upper rounded : Int) (qpos : 0 < q)
    (lower : (rounded - 1) * q < p) (bound : p ≤ upper * q) :
    rounded ≤ upper := by
  apply Int.le_of_not_gt
  intro over
  have order : upper ≤ rounded - 1 := by omega
  have scaled := Int.mul_le_mul_of_nonneg_right order (by omega : 0 ≤ q)
  omega

private abbrev Edge := Nat × Nat
private def edge (u v : Nat) : Edge := (min u v, max u v)
private def rim (order : List Nat) : List Edge :=
  (order.zip (order.drop 1 ++ order.take 1)).map (fun pair => edge pair.1 pair.2)

private def petersen : List Edge :=
  rim [0,1,2,3,4] ++ rim [5,7,9,6,8] ++ (List.range 5).map (fun i => (i,i+5))

private def wheel : List Edge :=
  rim [1,2,3,4,8,5,7,9,6] ++ (List.range 9).map (fun i => (0,i+1))

private def matchings (edges : List Edge) : Nat → List Nat → List (List Edge)
  | _, [] => [[]]
  | 0, _ :: _ => []
  | fuel + 1, u :: others => others.flatMap fun v =>
      let pair := edge u v
      if edges.contains pair then
        (matchings edges fuel (others.erase v)).map (pair :: ·)
      else []

private def rows := matchings petersen 5 (List.range 10)
private def patterns : List (List Edge) :=
  [[],[(2,7)],[(3,8)],[(6,8)],[(4,9),(6,8)],[(2,7),(3,8),(4,9)]]

private def sameEdges (a b : List Edge) : Bool :=
  a.length == b.length && a.all (fun e => b.contains e)

theorem sharpTwoPatternExample :
    rows.length = 6 ∧
    petersen.all (fun e => rows.flatten.count e == 2) = true ∧
    rows.all (fun a => rows.all (fun b => a.any (fun e => b.contains e))) = true ∧
    patterns.all (fun p => rows.any (fun row =>
      sameEdges (row.filter (fun e => !wheel.contains e)) p)) = true := by
  native_decide

private def hamiltonWheel : List Edge :=
  rim [1,2,3,4,9,7,5,8,6] ++ (List.range 9).map (fun i => (0,i+1))

theorem sharpThreeChordExample :
    sameEdges (petersen.filter (fun e => !hamiltonWheel.contains e))
      [(2,7),(3,8),(6,9)] = true := by native_decide

-- True marks an unavailable vertex in the ordered path remaining after a spoke is chosen.
private def tilePath : List Bool → Bool
  | [] => true
  | true :: rest => tilePath rest
  | false :: false :: rest => tilePath rest
  | _ => false

private def available (ring deleted : List Nat) (spoke : Nat) : Bool :=
  let pos := ring.idxOf spoke
  let path := ring.drop (pos + 1) ++ ring.take pos
  !deleted.contains spoke && tilePath (path.map deleted.contains)

private def allSubsets : List Nat → List (List Nat)
  | [] => [[]]
  | v :: rest =>
      let tail := allSubsets rest
      tail ++ tail.map (v :: ·)

private def testShortening (q : Nat) : Bool :=
  let ring := List.range q
  let small := ring.filter (fun v => v != 2 && v != 3)
  let endpoints := small.filter (· != 1)
  (allSubsets endpoints).all fun deleted =>
    ring.all fun v =>
      let surviving := if v == 2 then 0 else if v == 3 then 1 else v
      available ring deleted v == available small deleted surviving

theorem smallRimShortenings : ([7,9,11,13] : List Nat).all testShortening = true := by
  native_decide

end BergeFulkersonRound98
