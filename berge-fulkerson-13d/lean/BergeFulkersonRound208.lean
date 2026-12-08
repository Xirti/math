import Lean

namespace BergeFulkerson.Round208

theorem fourStatesDetermined (degree alpha beta both onlyE onlyF neither : Nat)
    (he : both + onlyE = alpha) (hf : both + onlyF = beta)
    (hrows : both + onlyE + onlyF + neither = degree) :
    onlyE = alpha - both ∧ onlyF = beta - both ∧
      neither + alpha + beta = degree + both := by
  omega

theorem crossingThreeTypeCuts
    (p q b s t : Nat)
    (hU : q + s + b = 3) (hV : p + t + b = 3)
    (hInter : p + q + b = 3)
    (hJ : 4 ≤ p + s) (hL : 4 ≤ q + t) : False := by
  omega

theorem sixWordMoment (six eight ten fixed : Nat)
    (hcount : six + eight + ten = 15)
    (hmoment : 6 * six + 8 * eight + 10 * ten + 8 * fixed = 112) :
    six = ten + 4 + 4 * fixed := by
  omega

theorem sixWordChain (six ten fixed pairs : Nat)
    (hcount : six = ten + 4 + 4 * fixed)
    (hchain : six + 3 ≤ pairs) (hpairs : pairs ≤ 10) :
    fixed = 0 ∧ 4 ≤ six ∧ six ≤ 7 ∧ ten ≤ 3 := by
  omega

theorem affineLabelHistogram (zeros ones doubles triples : Nat)
    (hcount : zeros + ones + doubles + triples = 8)
    (hsum : ones + 2 * doubles + 3 * triples = 14)
    (hsquare : ones + 4 * doubles + 9 * triples = 28) :
    (zeros = 1 ∧ ones = 0 ∧ doubles = 7 ∧ triples = 0) ∨
      (zeros = 0 ∧ ones = 3 ∧ doubles = 4 ∧ triples = 1) := by
  omega

end BergeFulkerson.Round208
