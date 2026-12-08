import Lean

namespace BergeFulkerson.Round50

private abbrev Edge := Nat × Nat

private def petersenEdges : List Edge :=
  [(0, 1), (0, 5), (5, 7), (1, 2), (1, 6), (6, 8), (2, 3), (2, 7),
   (7, 9), (3, 4), (3, 8), (5, 8), (0, 4), (4, 9), (6, 9)]

private def active : List Nat := [0, 3, 4, 9]

private def donorMask : Nat := 30531

private def shores : List Nat := List.range 10

private def allPorts : List (Nat × Edge) :=
  petersenEdges.zipIdx.map (fun (edge, i) => (i, edge)) ++
    ((petersenEdges.zipIdx.filter fun (_, i) => donorMask.testBit i).map
      fun (edge, i) => (15 + i, edge))

private def touches (v : Nat) (edge : Edge) : Bool :=
  edge.1 == v || edge.2 == v

private def localPorts (v : Nat) : List Nat :=
  (allPorts.filter fun (_, edge) => touches v edge).map Prod.fst

private def slotDegree (v mask : Nat) : Nat :=
  ((localPorts v).filter mask.testBit).length

private def localMask (v mask : Nat) : Nat :=
  ((localPorts v).zipIdx).foldl
    (fun count (port, i) => if mask.testBit port then count + 2 ^ i else count) 0

private abbrev Patterns := Nat × Nat × Nat × Nat

private def witnesses : List (Patterns × List Nat) :=
  [((56, 56, 7, 56), [14992, 813696010, 52445189, 134316384]),
   ((56, 56, 35, 56), [813701640, 9362, 52445189, 134316384]),
   ((49, 35, 42, 56), [830478344, 9362, 33604164, 136380705]),
   ((56, 42, 42, 56), [830478344, 9362, 35668485, 134316384]),
   ((7, 56, 49, 56), [947915272, 74896, 52477956, 4451]),
   ((21, 56, 49, 56), [947915272, 9362, 52477956, 69985]),
   ((14, 56, 49, 56), [947915272, 74896, 52445189, 37218]),
   ((28, 56, 49, 56), [947915272, 9362, 52445189, 102752]),
   ((7, 42, 56, 56), [964691976, 74896, 35701252, 4451]),
   ((14, 42, 56, 56), [964691976, 74896, 35668485, 37218]),
   ((28, 42, 56, 56), [964691976, 9362, 35668485, 102752]),
   ((35, 42, 56, 42), [6480, 545334280, 35701252, 419430563]),
   ((42, 42, 56, 42), [6480, 545334280, 35668485, 419463330]),
   ((35, 56, 49, 42), [6480, 545334280, 52477956, 402653859]),
   ((42, 56, 49, 42), [6480, 545334280, 52445189, 402686626]),
   ((35, 42, 28, 56), [6480, 813761544, 35701252, 151003299]),
   ((42, 42, 28, 56), [6480, 813761544, 35668485, 151036066]),
   ((56, 56, 21, 56), [6480, 813696010, 52445189, 134324896]),
   ((56, 50, 25, 56), [6480, 813696010, 2105381, 184664704]),
   ((56, 26, 13, 56), [6480, 813696010, 18883109, 167886976]),
   ((56, 50, 41, 56), [6480, 864027146, 2105381, 134333568]),
   ((49, 19, 11, 56), [16784208, 813696010, 2138148, 167854209]),
   ((35, 56, 52, 50), [6480, 8454696, 52477956, 939533443]),
   ((42, 56, 52, 50), [6480, 8454696, 52445189, 939566210]),
   ((35, 56, 44, 50), [6480, 8454696, 857776132, 134235267]),
   ((49, 49, 44, 22), [2103568, 8389162, 318824516, 671155329]),
   ((42, 56, 44, 50), [6480, 8454696, 857743365, 134268034]),
   ((35, 56, 37, 26), [6480, 276898344, 52477956, 671089795]),
   ((42, 56, 37, 26), [6480, 276898344, 52445189, 671122562]),
   ((49, 49, 38, 19), [270547216, 8389162, 50380868, 671155329]),
   ((56, 56, 14, 56), [52441108, 813696010, 19073, 134316384]),
   ((7, 56, 28, 56), [186654740, 813761544, 51840, 4451]),
   ((14, 56, 28, 56), [186654740, 813761544, 19073, 37218]),
   ((28, 56, 28, 56), [186654740, 813696010, 19073, 102752]),
   ((49, 56, 42, 7), [320868372, 25866, 536906368, 142671969]),
   ((49, 56, 42, 35), [320868372, 536880394, 51840, 142671969]),
   ((49, 56, 42, 14), [320868372, 8414218, 536906368, 134283617]),
   ((49, 56, 42, 42), [320868372, 545268746, 51840, 134283617]),
   ((35, 26, 25, 56), [21516, 33628304, 813729856, 153092899]),
   ((42, 26, 25, 56), [21516, 33628304, 813697089, 153125666]),
   ((56, 26, 41, 56), [21516, 33562770, 832571905, 134316384]),
   ((35, 50, 13, 56), [21516, 50406032, 813729856, 136315171]),
   ((42, 50, 13, 56), [21516, 50406032, 813697089, 136347938]),
   ((35, 56, 52, 26), [21516, 52494608, 536906368, 411050083]),
   ((42, 56, 52, 26), [21516, 52494608, 536873601, 411082850]),
   ((37, 56, 26, 56), [9362, 66344, 813729856, 186667013]),
   ((37, 56, 50, 56), [9362, 66344, 947918913, 52477956]),
   ((38, 56, 19, 56), [74896, 134222634, 813697089, 52477956]),
   ((52, 49, 19, 21), [9362, 142676520, 270551297, 587235396]),
   ((52, 49, 19, 49), [9362, 142676520, 807405825, 50380868]),
   ((52, 49, 19, 28), [9362, 134288168, 278939649, 587235396]),
   ((52, 56, 50, 56), [52429074, 947983368, 19073, 41060]),
   ((52, 56, 26, 56), [186716432, 813696010, 19073, 41060])]

private def validWitness (patterns : Patterns) (slots : List Nat) : Bool :=
  slots.length == 4 &&
    slots.all (fun slot => slot < 2 ^ 30) &&
    (List.range 30).all (fun port =>
      (slots.filter fun slot => slot.testBit port).length ==
        (if allPorts.any (fun (i, _) => i == port) then 1 else 0)) &&
    shores.all (fun v =>
      let ds := slots.map (slotDegree v)
      if active.contains v then
        ds.count 1 == 3 && ds.count 3 == 1
      else ds.all (fun d => d == 1)) &&
    ((active.zip [patterns.1, patterns.2.1, patterns.2.2.1, patterns.2.2.2]).all
      fun (v, pattern) => slots.any fun slot =>
        slotDegree v slot == 3 && localMask v slot == pattern)

theorem tableRoutesAllListedPatterns :
    (witnesses.all fun (patterns, slots) => validWitness patterns slots) = true := by
  native_decide

private def offers (a b c d : BitVec 64) (v t : Nat) : Bool :=
  match v with
  | 0 => a.getLsbD t
  | 1 => b.getLsbD t
  | 2 => c.getLsbD t
  | _ => d.getLsbD t

private def exchangeRequests : List (Nat × Nat × Nat) :=
  [(0, 37, 1), (0, 38, 0), (0, 44, 1), (0, 52, 0), (0, 56, 2), (1, 50, 0), (1, 56, 1), (2, 11, 2), (2, 11, 4), (2, 25, 2), (2, 37, 3), (2, 38, 0), (2, 42, 0), (2, 42, 2), (2, 44, 1), (2, 49, 2), (2, 56, 0), (2, 56, 1), (2, 56, 2), (3, 19, 2), (3, 22, 0), (3, 26, 2), (3, 50, 0), (3, 56, 1)]

private def exchangeOptions (triple input : Nat) : List Nat :=
  ((List.range 6).filter triple.testBit).map
    fun output => triple - 2 ^ output + 2 ^ input

theorem requestsOnlyInsertAnAbsentLabel :
    (exchangeRequests.all fun (v, triple, input) =>
      v < 4 && triple < 64 && input < 6 &&
        ((List.range 6).filter triple.testBit).length == 3 &&
        !triple.testBit input) = true := by
  decide

theorem donorOnlyUsesEdgesIncidentToStar :
    (petersenEdges.zipIdx.all fun ((u, v), i) =>
      donorMask.testBit i == (active.contains u || active.contains v)) = true ∧
    (active.map (fun v => (localPorts v).length)) = [6, 6, 6, 6] := by
  decide

private def obeys (a b c d : BitVec 64) : Bool :=
  a.getLsbD 56 && b.getLsbD 56 && c.getLsbD 56 && d.getLsbD 56 &&
    exchangeRequests.all (fun (v, triple, input) =>
      !offers a b c d v triple ||
        (exchangeOptions triple input).any (offers a b c d v))

private def permitsWitness (a b c d : BitVec 64) : Bool :=
  witnesses.any fun ((w, x, y, z), _) =>
    a.getLsbD w && b.getLsbD x && c.getLsbD y && d.getLsbD z

private abbrev Literal := Nat × Nat × Bool
private abbrev Clause := List Literal
private abbrev Formula := List Clause
private abbrev Assignment := Nat → Nat → Bool

private def opposite : Literal → Literal
  | (v, t, sign) => (v, t, !sign)

private def evaluates (values : Assignment) : Literal → Prop
  | (v, t, sign) => values v t = sign

private def satisfies (values : Assignment) (clauses : Formula) : Prop :=
  ∀ clause ∈ clauses, ∃ literal ∈ clause, evaluates values literal

private theorem oppositeFalse {values : Assignment} {literal : Literal}
    (h : evaluates values literal) : ¬ evaluates values (opposite literal) := by
  rcases literal with ⟨v, t, sign⟩
  cases sign <;> simp_all [evaluates, opposite]

private def restrict (literal : Literal) (clauses : Formula) : Formula :=
  (clauses.filter fun clause => !clause.contains literal).map
    fun clause => clause.filter fun entry => entry != opposite literal

private theorem restrictSound {values : Assignment} {clauses : Formula} {literal : Literal}
    (h : satisfies values clauses) (s : evaluates values literal) :
    satisfies values (restrict literal clauses) := by
  intro clause hm
  obtain ⟨original, inFilter, equation⟩ := List.mem_map.mp hm
  obtain ⟨entry, present, trueEntry⟩ := h original (List.mem_filter.mp inFilter).1
  have different : entry ≠ opposite literal := by
    intro equal
    rw [equal] at trueEntry
    exact oppositeFalse s trueEntry
  refine ⟨entry, ?_, trueEntry⟩
  rw [← equation]
  exact List.mem_filter.mpr ⟨present, by simp [different]⟩

private def unitOf : Formula → Option Literal
  | [] => none
  | [unit] :: _ => some unit
  | _ :: rest => unitOf rest

private theorem unitOccurs (clauses : Formula) (lit : Literal) :
    unitOf clauses = some lit → [lit] ∈ clauses := by
  induction clauses with
  | nil => simp [unitOf]
  | cons clause rest ih =>
    cases clause with
    | nil =>
      intro h
      exact List.mem_cons_of_mem [] (ih h)
    | cons input tail =>
      cases tail with
      | nil =>
        intro h
        have same : input = lit := Option.some.inj h
        cases same
        exact List.mem_cons_self
      | cons input2 tail2 =>
        intro h
        exact List.mem_cons_of_mem _ (ih h)

private def provesUnsat : Nat → Formula → Bool
  | 0, _ => false
  | fuel + 1, clauses =>
    if clauses.contains [] then true
    else
      match unitOf clauses with
      | some lit => provesUnsat fuel (restrict lit clauses)
      | none =>
        match clauses with
        | (lit :: _) :: _ =>
            provesUnsat fuel (restrict lit clauses) &&
              provesUnsat fuel (restrict (opposite lit) clauses)
        | _ => false

private theorem evaluatesEither (values : Assignment) (lit : Literal) :
    evaluates values lit ∨ evaluates values (opposite lit) := by
  rcases lit with ⟨v, t, sign⟩
  cases sign <;> cases hv : values v t <;> simp [evaluates, opposite, hv]

private theorem searchSound (fuel : Nat) (clauses : Formula) (values : Assignment) :
    provesUnsat fuel clauses = true → ¬ satisfies values clauses := by
  induction fuel generalizing clauses with
  | zero => simp [provesUnsat]
  | succ fuel ih =>
    intro check h
    by_cases empty : [] ∈ clauses
    · obtain ⟨entry, bad, _⟩ := h [] empty
      simp at bad
    · cases hu : unitOf clauses with
      | some lit =>
        have single := unitOccurs clauses lit hu
        obtain ⟨entry, member, good⟩ := h [lit] single
        have equal : entry = lit := by simpa using member
        rw [equal] at good
        have smaller : provesUnsat fuel (restrict lit clauses) = true := by
          simpa [provesUnsat, empty, hu] using check
        exact ih _ smaller (restrictSound h good)
      | none =>
        cases clauses with
        | nil => simp [provesUnsat, unitOf] at check
        | cons head tail =>
          cases head with
          | nil => exact empty (by simp)
          | cons lit rest =>
            have both :
                provesUnsat fuel (restrict lit ((lit :: rest) :: tail)) = true ∧
                provesUnsat fuel (restrict (opposite lit) ((lit :: rest) :: tail)) = true := by
              simpa [provesUnsat, empty, hu, Bool.and_eq_true] using check
            rcases evaluatesEither values lit with good | other
            · exact ih _ both.1 (restrictSound h good)
            · exact ih _ both.2 (restrictSound h other)

private def defaults : Formula := [[(0, 56, true)], [(1, 56, true)],
  [(2, 56, true)], [(3, 56, true)]]

private def exchangeClauses : Formula :=
  exchangeRequests.map fun (v, triple, input) =>
    (v, triple, false) :: (exchangeOptions triple input).map (fun t => (v, t, true))

private def witnessExclusions : Formula :=
  witnesses.map fun ((a, b, c, d), _) =>
    [(0, a, false), (1, b, false), (2, c, false), (3, d, false)]

private def formula : Formula := defaults ++ exchangeClauses ++ witnessExclusions

private theorem checkedFormula : provesUnsat 55 formula = true := by
  native_decide

theorem fourShoreSelection (a b c d : BitVec 64) :
    obeys a b c d = true → permitsWitness a b c d = true := by
  intro seed
  by_cases yes : permitsWitness a b c d = true
  · exact yes
  have allDefault :
      a.getLsbD 56 = true ∧ b.getLsbD 56 = true ∧
      c.getLsbD 56 = true ∧ d.getLsbD 56 = true ∧
      (exchangeRequests.all fun (v, triple, input) =>
        !offers a b c d v triple ||
          (exchangeOptions triple input).any (offers a b c d v)) = true := by
    simpa [obeys, Bool.and_eq_true, and_assoc] using seed
  have hFormula : satisfies (offers a b c d) formula := by
    intro clause member
    rcases List.mem_append.mp member with inLeft | last
    · rcases List.mem_append.mp inLeft with first | middle
      · simp only [defaults, List.mem_cons, List.not_mem_nil, or_false] at first
        rcases first with rfl | rfl | rfl | rfl
        · exact ⟨(0, 56, true), by simp, allDefault.1⟩
        · exact ⟨(1, 56, true), by simp, allDefault.2.1⟩
        · exact ⟨(2, 56, true), by simp, allDefault.2.2.1⟩
        · exact ⟨(3, 56, true), by simp, allDefault.2.2.2.1⟩
      · obtain ⟨⟨v, t, input⟩, listed, rfl⟩ := List.mem_map.mp middle
        have check := List.all_eq_true.mp allDefault.2.2.2.2 _ listed
        by_cases missing : offers a b c d v t = false
        · exact ⟨(v, t, false), by simp, missing⟩
        have witness : (exchangeOptions t input).any (offers a b c d v) = true := by
          simpa [show offers a b c d v t = true from by cases h : offers a b c d v t <;> simp_all] using check
        obtain ⟨option, selected, good⟩ := List.any_eq_true.mp witness
        have inTail : (v, option, true) ∈
            (exchangeOptions t input).map (fun x => (v, x, true)) :=
          List.mem_map.mpr ⟨option, selected, rfl⟩
        exact ⟨(v, option, true), List.mem_cons_of_mem _ inTail, good⟩
    · obtain ⟨⟨⟨w, x, y, z⟩, slots⟩, listed, rfl⟩ := List.mem_map.mp last
      have never : ¬ (a.getLsbD w && b.getLsbD x && c.getLsbD y && d.getLsbD z) = true := by
        intro all
        exact yes (List.any_eq_true.mpr ⟨_, listed, all⟩)
      cases ha : a.getLsbD w
      · exact ⟨(0, w, false), by simp, ha⟩
      cases hb : b.getLsbD x
      · exact ⟨(1, x, false), by simp, hb⟩
      cases hc : c.getLsbD y
      · exact ⟨(2, y, false), by simp, hc⟩
      cases hd : d.getLsbD z
      · exact ⟨(3, z, false), by simp, hd⟩
      · simp [ha, hb, hc, hd] at never
  exact False.elim (searchSound 55 formula (offers a b c d) checkedFormula hFormula)

end BergeFulkerson.Round50
