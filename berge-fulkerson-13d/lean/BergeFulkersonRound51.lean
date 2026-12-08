import Lean

namespace BergeFulkerson.Round51

private abbrev Edge := Nat × Nat
private abbrev Template := Nat × Nat × Nat

theorem reachablePortCount (degree roots minority left right labels incoming : Int)
    (reached : left = right + roots)
    (counted : degree * left - labels + incoming = degree * (right + minority)) :
    labels = degree * (roots - minority) + incoming := by
  rw [reached, Int.mul_add, Int.mul_add] at counted
  rw [Int.mul_sub]
  omega

private def edges : List Edge :=
  [(0, 1), (0, 5), (5, 7), (1, 2), (1, 6), (6, 8), (2, 3), (2, 7),
   (7, 9), (3, 4), (3, 8), (5, 8), (0, 4), (4, 9), (6, 9)]

private def active : List Nat := [3, 4, 6, 8, 9]
private def donorMask : Nat := 32624

private def allPorts : List (Nat × Edge) :=
  edges.zipIdx.map (fun (edge, i) => (i, edge)) ++
    ((edges.zipIdx.filter fun (_, i) => donorMask.testBit i).map
      fun (edge, i) => (15 + i, edge))

private def localPorts (v : Nat) : List Nat :=
  (allPorts.filter fun (_, edge) => edge.1 == v || edge.2 == v).map Prod.fst

private def slotDegree (v mask : Nat) : Nat :=
  ((localPorts v).filter mask.testBit).length

private def localMask (v mask : Nat) : Nat :=
  ((localPorts v).zipIdx).foldl
    (fun count (port, i) => if mask.testBit port then count + 2 ^ i else count) 0

private def validSlots (slots : List Nat) : Bool :=
  slots.length == 4 &&
    slots.all (fun slot => slot < 2 ^ 30) &&
    (List.range 30).all (fun port =>
      (slots.filter fun slot => slot.testBit port).length ==
        (if allPorts.any (fun (i, _) => i == port) then 1 else 0)) &&
    (List.range 10).all (fun v =>
      let ds := slots.map (slotDegree v)
      if active.contains v then
        ds.count 1 == 3 && ds.count 3 == 1
      else ds.all (fun d => d == 1))

private def patterns (slots : List Nat) : List Nat :=
  active.map fun v =>
    match slots.find? (fun s => slotDegree v s == 3) with
    | none => 0
    | some s => localMask v s

private def templates : List Template :=
  [3, 4, 5].flatMap fun minority =>
    let dClass := if minority == 5 then 16 else 32
    ([1, 2, 3, 4, 5, 6].map fun yClass => (minority, dClass + yClass, 0)) ++
      [(minority, dClass, 7)]

private def allows (template : Template) (triple : Nat) : Bool :=
  let (minority, firstClass, secondClass) := template
  let others := (List.range 6).filter (fun i => i != minority && triple.testBit i)
  if !triple.testBit minority then false else
    match others with
    | [a, b] =>
      firstClass.testBit a != firstClass.testBit b ||
        secondClass.testBit a != secondClass.testBit b
    | _ => false

private def templateCodes := List.range 21

private def templateMasks : Array Nat :=
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 51, 0, 45, 30, 0, 0, 0, 0, 6528, 0, 5760, 3840, 0, 0, 10965, 13158, 0, 15480, 0, 0, 0, 0, 0, 0, 835584, 0, 737280, 491520, 0, 0, 1392746, 1671257, 0, 1966151, 0, 0, 0, 0, 1750272, 1469568, 0, 1172352, 0, 0, 0, 2097151, 0, 0, 0, 0, 0, 0, 0]

private def acceptedBy (triple : Nat) : Nat := templateMasks[triple]?.getD 0

theorem maskTableCorrect : (templateCodes.all fun t =>
    (List.range 64).all fun p => (acceptedBy p).testBit t ==
      (templates[t]?.map (fun template => allows template p)).getD false) = true := by
  native_decide

private def triangleAllows (triple : Nat) : Bool :=
  (List.range 3).all fun i => triple.testBit i != triple.testBit (i + 3)

theorem triangleRejectsSomeTripleOfEveryTemplate :
    (templates.all fun t => (List.range 64).any fun p => allows t p && !triangleAllows p) =
      true := by
  native_decide

private def witnesses : List (List Nat) :=
  [
   [134228624, 119537953, 21516, 815267906],
   [605557888, 810, 455082004, 8415297],
   [102256768, 2098962, 964691976, 8293],
   [67114280, 455082004, 546840642, 19073],
   [6480, 8389162, 958940164, 101720193],
   [6480, 419430444, 582493186, 67125889],
   [6480, 1589890, 1065354248, 2105381],
   [6480, 8389162, 1008215168, 52445189],
   [6480, 134235148, 537395874, 397418497],
   [6480, 188227620, 813696010, 67125889],
   [102765840, 538444418, 427837448, 8293],
   [6480, 419430444, 533634, 649085441],
   [411052112, 810, 639111296, 18891781],
   [639111296, 810, 153101332, 276842561],
   [6480, 533634, 1016070696, 52445189],
   [6480, 134235148, 834142722, 100671649],
   [6480, 253248128, 813696010, 2105381],
   [68686176, 9362, 947915272, 52445189],
   [68162824, 186654740, 814219362, 19073],
   [6480, 538444418, 528499720, 2105381],
   [6480, 151003180, 850920450, 67125889],
   [402655888, 120586497, 21516, 545792098],
   [6480, 134235148, 538444418, 396369953],
   [6480, 456654884, 545268746, 67125889],
   [6480, 8389162, 1041768576, 18891781],
   [411052112, 120586497, 21516, 537395874],
   [6480, 739771520, 8389162, 320888837],
   [102765840, 151003180, 815267906, 19073],
   [6480, 455606276, 546317354, 67125889],
   [153094928, 101720193, 21516, 814219362],
   [202899808, 52441108, 813696010, 19073],
   [6480, 134235148, 805839522, 128974849],
   [6480, 533634, 1032847400, 35668485],
   [6480, 452985900, 548937730, 67125889],
   [639111296, 810, 421528596, 8415297],
   [6480, 571999874, 494944264, 2105381],
   [67114280, 186654740, 815267906, 19073],
   [6480, 422052868, 8389162, 638607489],
   [111154192, 419430444, 538452290, 19073],
   [411052112, 810, 605557888, 52445189],
   [6480, 236470400, 830473738, 2105381],
   [6480, 8389162, 976757764, 83902593],
   [6480, 134235148, 330833954, 603980417],
   [6480, 134235148, 823664770, 111149601],
   [6480, 185607180, 816316450, 67125889],
   [6480, 187179012, 814744618, 67125889],
   [68686176, 455082004, 545268746, 19073],
   [520094864, 810, 545806400, 3153925],
   [153619200, 101732496, 813696010, 8293],
   [478158928, 52431137, 21516, 538444418],
   [68162824, 455082004, 545792098, 19073],
   [6480, 533634, 1015022088, 53493797],
   [6480, 422052868, 545276458, 101720193],
   [6480, 773324928, 8389162, 287335429],
   [6480, 184558636, 817364994, 67125889],
   [134220112, 8389162, 874001536, 52445189],
   [67113296, 8389162, 992493572, 1059969],
   [6480, 134235148, 806888066, 127926305],
   [530752, 118497921, 134235148, 815792178],
   [530752, 134235148, 832569906, 101720193],
   [68686176, 9362, 964691976, 35668485],
   [102765840, 419430444, 546840642, 19073],
   [2103568, 8389162, 1041768576, 16794693],
   [100667688, 421528596, 546840642, 19073],
   [111154192, 538444418, 419449096, 8293],
   [153619200, 101720193, 21516, 813695090],
   [69210384, 533634, 965740584, 33571397],
   [10491920, 419430444, 572007746, 67125889],
   [6480, 153625604, 8389162, 907034753],
   [75501648, 538444418, 453004552, 2105381],
   [6480, 419430444, 537420930, 112198145],
   [411052112, 119537953, 21516, 538444418],
   [134744384, 53489716, 813696010, 67125889],
   [478158928, 810, 538451072, 52445189],
   [2103568, 134235148, 830997090, 101720193],
   [6480, 533634, 797983240, 270532645],
   [6480, 134235148, 34087042, 900727329],
   [68686176, 186654740, 813696010, 19073],
   [6480, 134235148, 822616226, 112198145],
   [153094928, 102256768, 813696010, 8293],
   [134220112, 268440108, 533634, 665862145],
   [530752, 134235148, 536871602, 397418497],
   [8394832, 456654884, 536880394, 67125889],
   [134220112, 50352652, 533634, 883949601],
   [520094864, 8919104, 537936650, 2105381],
   [75501648, 134235148, 538444418, 320874785],
   [2103568, 419955780, 579870762, 67125889],
   [202899808, 9362, 813701640, 52445189],
   [6480, 261095944, 537420930, 270532645],
   [6480, 454034444, 547889186, 67125889],
   [8394832, 790102656, 268453130, 2105381],
   [419432592, 101716232, 547898882, 8293],
   [67113296, 533634, 948963880, 52445189],
   [2103568, 533634, 956317740, 110101057],
   [6480, 35145346, 1031798792, 2105381],
   [6480, 134235148, 833094178, 101720193],
   [153094928, 101720193, 544868, 813696010],
   [6480, 402653740, 537420930, 128974849],
   [67637568, 1065618, 998247432, 2105381],
   [513811472, 810, 538447940, 16795777],
   [6480, 672138284, 329785346, 67125889],
   [8394832, 538444418, 520111368, 2105381],
   [8394832, 385876641, 134235148, 540549378],
   [201326928, 8389162, 806894720, 52445189],
   [102256768, 810, 153101332, 813697089],
   [102765840, 1589890, 964691976, 8293],
   [520094864, 8389162, 537418048, 3153925],
   [6480, 790102656, 276841482, 2105381],
   [6480, 202916992, 864027146, 2105381],
   [6480, 588776578, 478167560, 2105381],
   [530752, 8389162, 991969300, 68166785],
   [6480, 402653740, 533634, 665862145],
   [452988048, 810, 612913216, 3153925],
   [134220112, 16789548, 850920450, 67125889],
   [153619200, 638587024, 276841482, 8293],
   [530752, 235946128, 8389162, 824189957],
   [520094864, 530752, 8389162, 540041221],
   [6480, 455606276, 545276458, 68166785],
   [69210384, 134235148, 34087042, 831523425],
   [479731808, 52429074, 21516, 536873601],
   [8394832, 134235148, 322445602, 603980417],
   [6480, 117449377, 134235148, 817364994],
   [101716232, 421528596, 545792098, 19073],
   [67113296, 134235148, 538444418, 329263137],
   [134220112, 126882312, 537420930, 270532645],
   [6480, 58721322, 943202308, 67125889],
   [67113296, 533634, 965740584, 35668485],
   [2627840, 8389162, 956318804, 101720193],
   [6480, 168837164, 533634, 899678721],
   [134220112, 268440108, 537420930, 128974849],
   [153619200, 100671649, 21516, 814743634],
   [530752, 202392720, 864027146, 2105381],
   [6480, 134235148, 62390306, 872424065],
   [411052112, 810, 540545028, 117458049],
   [142608464, 533634, 655381256, 270532645],
   [2103568, 706217028, 8389162, 352346241],
   [8394832, 151003180, 808976642, 100681345],
   [102765840, 672661572, 293609514, 19073],
   [6480, 59769866, 942153764, 67125889],
   [221250352, 533634, 33574924, 813697089],
   [67113296, 533634, 957366284, 44042785],
   [134220112, 533634, 343953928, 590348325],
   [6480, 184566284, 533634, 883949601],
   [69210384, 134235148, 832045634, 33564833],
   [134220112, 126882312, 805848194, 2105381],
   [67113296, 135810176, 8389162, 857743365],
   [134220112, 8389162, 842544132, 83902593],
   [220201744, 533634, 33574924, 814745697],
   [8394832, 773324928, 285230858, 2105381],
   [102765840, 8389162, 941105220, 16795777],
   [2103568, 8389162, 974660676, 83902593],
   [530752, 386925185, 134235148, 547364914],
   [18881296, 35135650, 134235148, 880803905],
   [469762704, 60819489, 21516, 538452290],
   [6480, 705691692, 296231938, 67125889],
   [33561936, 151003180, 817364994, 67125889],
   [68686176, 134235148, 329261074, 536873601],
   [2103568, 151528516, 848298026, 67125889],
   [150997840, 110104584, 805848194, 2105381],
   [530752, 8389162, 958415892, 101720193],
   [276838480, 52953346, 134235148, 605029025],
   [2103568, 169362500, 8389162, 889200769],
   [530752, 202392720, 8389162, 857743365],
   [2103568, 134235148, 832045634, 100671649],
   [530752, 456130612, 545268746, 67125889],
   [3676448, 58720338, 939533324, 67125889],
   [67113296, 455606276, 545276458, 1059969],
   [6480, 134235148, 45613602, 889200769],
   [6480, 50864770, 134235148, 883949601],
   [251667600, 530752, 8389162, 808468485],
   [6480, 118497921, 134235148, 816316450],
   [2103568, 419430444, 533634, 646988353],
   [201326928, 533634, 814750248, 52445189],
   [142608464, 655889024, 268453130, 2105381],
   [67113296, 134235148, 823664770, 44042785],
   [452988048, 67637568, 8389162, 540041221],
   [134220112, 8389162, 907554944, 18891781],
   [67637568, 674234388, 8389162, 318794881],
   [201335440, 50334049, 21516, 817364994],
   [67113296, 318769825, 674758660, 8414218],
   [2103568, 152051724, 805848194, 109052513],
   [6480, 319292034, 747652104, 2105381],
   [136317200, 17314884, 848298026, 67125889],
   [18881296, 533634, 244318216, 805322853],
   [67113296, 1589890, 998247432, 2105381],
   [268450128, 128974849, 134235148, 537395874],
   [2103568, 773324928, 8389162, 285238341]]

private def step (template : Nat) (rows : List (List Nat)) : List (List Nat) :=
  rows.filterMap fun row =>
    match row with
    | [] => none
    | head :: tail => if (acceptedBy head).testBit template then some tail else none

private def finalMasks : List (List Nat) → Nat
  | [] => 0
  | [] :: rows => finalMasks rows
  | (p :: _) :: rows => acceptedBy p ||| finalMasks rows

private def covers : Nat → List (List Nat) → Bool
  | 0, rows => !rows.isEmpty
  | 1, rows => templateCodes.all (finalMasks rows).testBit
  | n + 2, rows => templateCodes.all fun t => covers (n + 1) (step t rows)

private def admits : List Nat → List Nat → Bool
  | [], _ => true
  | _ :: _, [] => false
  | t :: ts, p :: ps => (acceptedBy p).testBit t && admits ts ps

private theorem finalMasksSound (rows : List (List Nat)) (t : Nat)
    (checked : (finalMasks rows).testBit t = true) :
    ∃ row ∈ rows, admits [t] row = true := by
  induction rows with
  | nil => simp [finalMasks] at checked
  | cons row rows ih =>
    cases row with
    | nil =>
      obtain ⟨r, hr, fits⟩ := ih checked
      exact ⟨r, by simp [hr], fits⟩
    | cons p ps =>
      simp only [finalMasks, Nat.testBit_or, Bool.or_eq_true] at checked
      rcases checked with hp | hr
      · exact ⟨p :: ps, by simp, by simp [admits, hp]⟩
      · obtain ⟨r, hin, fits⟩ := ih hr
        exact ⟨r, by simp [hin], fits⟩

private theorem coversSound (requested : List Nat) (rows : List (List Nat))
    (checked : covers requested.length rows = true)
    (inTemplates : ∀ t ∈ requested, t ∈ templateCodes) :
    ∃ row ∈ rows, admits requested row = true := by
  induction requested generalizing rows with
  | nil =>
    cases rows with
    | nil => simp [covers] at checked
    | cons first rest => exact ⟨first, by simp, rfl⟩
  | cons t ts ih =>
    have ht : t ∈ templateCodes := inTemplates t (by simp)
    cases ts with
    | nil => exact finalMasksSound rows t ((List.all_eq_true.mp checked) t ht)
    | cons a as =>
      have hstep : covers (a :: as).length (step t rows) = true :=
        (List.all_eq_true.mp checked) t ht
      have htail : ∀ u ∈ a :: as, u ∈ templateCodes :=
        fun u hu => inTemplates u (List.mem_cons_of_mem t hu)
      obtain ⟨tail, inStep, tailFits⟩ := ih (step t rows) hstep htail
      obtain ⟨row, inRows, inFilter⟩ := List.mem_filterMap.mp inStep
      cases row with
      | nil => simp [step] at inFilter
      | cons head rest =>
        change (if (acceptedBy head).testBit t then some rest else none) = some tail at inFilter
        by_cases h : (acceptedBy head).testBit t = true
        · have hre : rest = tail := by simpa [h] using inFilter
          exact ⟨head :: rest, inRows, by simp [admits, h, hre, tailFits]⟩
        · simp [h] at inFilter

theorem donorIsFiveCycleAndSpokes :
    (edges.zipIdx.all fun ((u, v), i) =>
      donorMask.testBit i == (active.contains u || active.contains v)) = true ∧
    (active.map (fun v => (localPorts v).length)) = [6, 6, 6, 6, 6] := by
  decide

theorem allWitnessesValid : witnesses.all validSlots = true := by
  native_decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem tablesCoverAllTemplates : covers 5 (witnesses.map patterns) = true := by
  native_decide

theorem existsValidRouting (requested : List Nat) (len : requested.length = 5)
    (inTemplates : ∀ t ∈ requested, t ∈ templateCodes) :
    ∃ slots, validSlots slots = true ∧ admits requested (patterns slots) = true := by
  have h : covers requested.length (witnesses.map patterns) = true := by
    rw [len]
    exact tablesCoverAllTemplates
  obtain ⟨row, hrow, fits⟩ := coversSound requested (witnesses.map patterns) h inTemplates
  obtain ⟨slots, hslots, rfl⟩ := List.mem_map.mp hrow
  exact ⟨slots, List.all_eq_true.mp allWitnessesValid slots hslots, fits⟩

end BergeFulkerson.Round51
