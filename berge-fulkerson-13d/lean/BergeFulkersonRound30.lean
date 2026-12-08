import Lean

namespace BergeFulkerson.Round30

private def labels : List Nat := [0, 1, 2]
private def parities : List Bool := [false, true]
private def representatives : List (Nat × Nat) := [(0,0),(0,1),(1,0),(1,1),(1,2)]

private def pairClass (left right : Nat) : Nat :=
  if left = 0 then
    if right = 0 then 0 else 1
  else if right = 0 then 2
  else if left = right then 3
  else 4

private def innerParity (code : Nat) : Bool := code / 1024 == 1

private def parityIndex (bit : Bool) : Nat := if bit then 1 else 0

private def permits (code left right : Nat) (bit : Bool) : Bool :=
  code.testBit (2 * pairClass left right + parityIndex bit)

private def encode (inner : Bool) (relation : Nat → Nat → Bool → Bool) : Nat :=
  representatives.zipIdx.foldl
    (fun code ((a,b), i) =>
      let evenBit := if relation a b false then 2 ^ (2 * i) else 0
      let oddBit := if relation a b true then 2 ^ (2 * i + 1) else 0
      code + evenBit + oddBit)
    (if inner then 1024 else 0)

private def singleEdge : Nat :=
  encode false (fun a b bit => bit == ((a + b) % 3 != 0))

private def seriesCode (left right : Nat) (join : Bool) : Nat :=
  encode (Bool.xor (Bool.xor (innerParity left) (innerParity right)) join)
    (fun a b bit =>
      let needed := Bool.xor (Bool.xor bit (innerParity left)) join
      labels.any (fun c => permits left a c bit && permits right c b needed))

private def parallelCode (left right : Nat) : Nat :=
  encode (Bool.xor (innerParity left) (innerParity right))
    (fun a b bit =>
      parities.any (fun first => permits left a b first &&
        permits right a b (Bool.xor bit first)))

private def commonLowerCodes : List Nat :=
  [509,511,766,767,828,855,893,894,895,939,957,958,959,983,1003,1021,1022,1023]

private def bothInnerParities (lowerCodes : List Nat) : List Nat :=
  lowerCodes ++ lowerCodes.map (1024 + ·)

private def family (hasDirectEdge : Bool) : List Nat :=
  if hasDirectEdge then 425 :: bothInnerParities (commonLowerCodes ++ [491,727])
  else bothInnerParities (commonLowerCodes ++ [471,747])

private theorem edge_is_in_family : singleEdge ∈ family true := by
  native_decide

private theorem series_table_closed :
    ∀ leftDirect rightDirect : Bool,
      ((family leftDirect).all fun left =>
        (family rightDirect).all fun right =>
          parities.all fun join => (family false).contains (seriesCode left right join))
        = true := by
  native_decide

private theorem parallel_table_closed :
    ∀ leftDirect rightDirect : Bool, (leftDirect && rightDirect) = false →
      ((family leftDirect).all fun left =>
        (family rightDirect).all fun right =>
          (family (leftDirect || rightDirect)).contains (parallelCode left right)) = true := by
  native_decide

private theorem table_covers_root :
    ∀ direct : Bool,
      ((family direct).all fun code =>
        labels.all fun a => parities.all fun bit =>
          labels.any fun b => permits code a b bit) = true := by
  native_decide

inductive TerminalRelation where
  | equal
  | opposite
  | distinct
  | notOpposite

private def relations : List TerminalRelation :=
  [.equal,.opposite,.distinct,.notOpposite]

private def relates (relation : TerminalRelation) (a b : Nat) : Bool :=
  match relation with
  | .equal => a == b
  | .opposite => (a + b) % 3 == 0
  | .distinct => a != b
  | .notOpposite => (a + b) % 3 != 0

private theorem table_contains_elementary_relations :
    ∀ direct : Bool,
      ((family direct).all fun code =>
        parities.all fun bit =>
          relations.any fun relation =>
            labels.all fun a => labels.all fun b =>
              !relates relation a b || permits code a b bit) = true := by
  native_decide

private def excludesOnlyOne (code : Nat) (bit : Bool) : Bool :=
  ([TerminalRelation.distinct, .notOpposite]).any fun relation =>
    labels.all fun a => labels.all fun b =>
      !relates relation a b || permits code a b bit

private theorem table_has_a_parity_with_one_exclusion_per_row :
    ∀ direct : Bool,
      ((family direct).all fun code => parities.any (excludesOnlyOne code)) = true := by
  native_decide

inductive Network : Bool → Type where
  | edge : Network true
  | series {leftDirect rightDirect : Bool}
      (left : Network leftDirect) (right : Network rightDirect) (join : Bool) : Network false
  | parallel {leftDirect rightDirect : Bool}
      (left : Network leftDirect) (right : Network rightDirect)
      (simple : (leftDirect && rightDirect) = false) : Network (leftDirect || rightDirect)

private def signature : {direct : Bool} → Network direct → Nat
  | _, .edge => singleEdge
  | _, .series left right join => seriesCode (signature left) (signature right) join
  | _, .parallel left right _ => parallelCode (signature left) (signature right)

theorem arbitrary_size_network_signature_in_family {direct : Bool} (network : Network direct) :
    signature network ∈ family direct := by
  induction network with
  | edge => exact edge_is_in_family
  | @series leftDirect rightDirect left right join leftMem rightMem =>
    have byLeft :=
      List.all_eq_true.mp (series_table_closed leftDirect rightDirect) (signature left) leftMem
    have byRight := List.all_eq_true.mp byLeft (signature right) rightMem
    have joinMem : join ∈ parities := by cases join <;> decide
    have result := List.all_eq_true.mp byRight join joinMem
    exact List.contains_iff_mem.mp result
  | @parallel leftDirect rightDirect left right simple leftMem rightMem =>
    have byLeft := List.all_eq_true.mp (parallel_table_closed leftDirect rightDirect simple)
      (signature left) leftMem
    have result := List.all_eq_true.mp byLeft (signature right) rightMem
    exact List.contains_iff_mem.mp result

theorem arbitrary_size_network_admits_each_root_label_and_parity
    {direct : Bool} (network : Network direct) (a : Nat) (aValid : a ∈ labels) (bit : Bool) :
    ∃ b ∈ labels, permits (signature network) a b bit = true := by
  have stateValid := arbitrary_size_network_signature_in_family network
  have byState := List.all_eq_true.mp (table_covers_root direct) (signature network) stateValid
  have byLabel := List.all_eq_true.mp byState a aValid
  have bitValid : bit ∈ parities := by cases bit <;> decide
  exact List.any_eq_true.mp (List.all_eq_true.mp byLabel bit bitValid)

theorem arbitrary_size_network_contains_a_terminal_relation {direct : Bool}
    (network : Network direct) (bit : Bool) :
    ∃ relation ∈ relations, ∀ a ∈ labels, ∀ b ∈ labels,
      relates relation a b = true → permits (signature network) a b bit = true := by
  have stateValid := arbitrary_size_network_signature_in_family network
  have byState := List.all_eq_true.mp (table_contains_elementary_relations direct)
    (signature network) stateValid
  have bitValid : bit ∈ parities := by cases bit <;> decide
  obtain ⟨relation, belongs, allPairs⟩ :=
    List.any_eq_true.mp (List.all_eq_true.mp byState bit bitValid)
  refine ⟨relation, belongs, ?_⟩
  intro a aValid b bValid relatesPair
  have found := List.all_eq_true.mp (List.all_eq_true.mp allPairs a aValid) b bValid
  simpa [relatesPair] using found

theorem arbitrary_size_network_has_a_parity_with_one_exclusion_per_row {direct : Bool}
    (network : Network direct) :
    ∃ bit ∈ parities, excludesOnlyOne (signature network) bit = true := by
  have stateValid := arbitrary_size_network_signature_in_family network
  exact List.any_eq_true.mp
    (List.all_eq_true.mp (table_has_a_parity_with_one_exclusion_per_row direct)
      (signature network) stateValid)

end BergeFulkerson.Round30
