import Lean

namespace BergeFulkerson.Round234

theorem disjointShoreBudget (n s t o l r both excess : Nat)
    (hs : 7 ≤ s) (ht : 7 ≤ t) (hso : s % 2 = 1) (hto : t % 2 = 1)
    (hsize : n = s + t + o) (hn : n ≤ 22) (hne : n % 2 = 0)
    (hl : 6 ≤ l) (hr : 6 ≤ r) (hlo : l ≤ o) (hro : r ≤ o)
    (hi : l + r ≤ both + o) (hboth : both ≤ o)
    (hex : excess + n = 24) (hneed : both ≤ excess + 2) :
    s = 7 ∧ t = 7 ∧ l = 6 ∧ r = 6 ∧
    ((n = 20 ∧ o = 6 ∧ both = 6 ∧ excess = 4) ∨
     (n = 22 ∧ o = 8 ∧ both = 4 ∧ excess = 2)) := by
  omega

theorem sevenShoreSinglePortImpossible (heavy : Nat)
    (hdegree : 2 * heavy = 1 + 6 * 2) : False := by
  omega

theorem commonHeavyCutSlack (width used rest : Nat)
    (hwidth : 7 ≤ width) (hused : 2 * used ≤ width)
    (hdefinition : rest + used = width) : 4 ≤ rest := by
  omega

theorem tightSmallRowsHaveBridge (y a : Nat)
    (hy : 1 ≤ y) (hodd : y % 2 = 1)
    (hB : 3 * y + a = 11) (hx : 7 ≤ y + a) :
    y = 1 ∧ a = 8 := by
  omega

theorem activeFlipIsUnique (changes : List Nat)
    (h : ∀ a ∈ changes, a = 0 ∨ a = 6) (hs : changes.sum = 6) :
    (changes.filter (· == 6)).length = 1 := by
  have sums : ∀ xs : List Nat, (∀ a ∈ xs, a = 0 ∨ a = 6) →
      xs.sum = 6 * (xs.filter (· == 6)).length := by
    intro xs hx
    induction xs with
    | nil => simp
    | cons a as ih =>
      have hh := ih (fun b hb => hx b (by simp [hb]))
      rcases hx a (by simp) with h0 | h6
      · simp [h0,hh]
      · simp [h6,hh]; omega
  have hsum := sums changes h
  omega

end BergeFulkerson.Round234
