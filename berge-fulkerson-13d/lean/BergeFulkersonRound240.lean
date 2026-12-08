import Lean

namespace BergeFulkerson.Round240

theorem sixDegreeRatios (q h : Nat)
    (hq : 1 ≤ q) (hqh : q < h) (hqu : q ≤ 3)
    (hhu : h ≤ 5) (ht : 6 * h ≤ 13 * q) :
    2 * q = h ∨ 5 * q = 3 * h ∨ 3 * q = 2 * h ∨ 4 * q = 3 * h := by
  omega

theorem thirdAndQuarterRatiosImpossible (n units chosen q h : Nat)
    (horder : 2 * (2 * h + 1) ≤ n)
    (hlimit : 2 * units + n ≤ 46)
    (hused : 2 * (2 * h + 1) ≤ 12 + chosen)
    (hcases : (q = 3 ∧ h = 5 ∧ 5 * (units - 12) ≥ 3 * (chosen - 2)) ∨
              (q = 3 ∧ h = 4 ∧ 4 * (units - 12) ≥ 3 * (chosen - 2)))
    (hun : 12 ≤ units) : False := by
  omega

set_option maxHeartbeats 1000000 in
theorem privateCutProfiles (u d t a b c : Nat)
    (hcenter : u + d + t = 7) (hextra : d + 2 * t + a + 2 * b + 3 * c = 3) :
    (u = 7 ∧ d = 0 ∧ t = 0 ∧ a = 3 ∧ b = 0 ∧ c = 0) ∨
    (u = 7 ∧ d = 0 ∧ t = 0 ∧ a = 1 ∧ b = 1 ∧ c = 0) ∨
    (u = 7 ∧ d = 0 ∧ t = 0 ∧ a = 0 ∧ b = 0 ∧ c = 1) ∨
    (u = 6 ∧ d = 1 ∧ t = 0 ∧ a = 2 ∧ b = 0 ∧ c = 0) ∨
    (u = 6 ∧ d = 1 ∧ t = 0 ∧ a = 0 ∧ b = 1 ∧ c = 0) ∨
    (u = 5 ∧ d = 2 ∧ t = 0 ∧ a = 1 ∧ b = 0 ∧ c = 0) ∨
    (u = 6 ∧ d = 0 ∧ t = 1 ∧ a = 1 ∧ b = 0 ∧ c = 0) ∨
    (u = 4 ∧ d = 3 ∧ t = 0 ∧ a = 0 ∧ b = 0 ∧ c = 0) ∨
    (u = 5 ∧ d = 1 ∧ t = 1 ∧ a = 0 ∧ b = 0 ∧ c = 0) := by
  have ht : t = 0 ∨ t = 1 := by omega
  have hc : c = 0 ∨ c = 1 := by omega
  have hb : b = 0 ∨ b = 1 := by omega
  have hd : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
  rcases ht with rfl | rfl <;> rcases hc with rfl | rfl <;>
    rcases hb with rfl | rfl <;> rcases hd with rfl | rfl | rfl | rfl <;> simp_all <;> omega

theorem affordablePrivateCutProfiles (u d t a b c otherRows saving : Nat)
    (hcenter : u + d + t = 7) (hextra : d + 2 * t + a + 2 * b + 3 * c = 3)
    (hbase : u + 3 * d + 4 * t + 2 * a + 4 * b + 5 * c ≤ otherRows + saving)
    (hrows : otherRows ≤ 12) (hsave : saving ≤ 1) (hsaveDouble : saving ≤ d) :
    11 ≤ otherRows ∧
    (otherRows = 11 → saving = 1 ∧ u = 5 ∧ d = 1 ∧ t = 1) ∧
    (saving = 0 →
      (u = 7 ∧ c = 1) ∨ (u = 6 ∧ t = 1 ∧ a = 1) ∨ (u = 5 ∧ d = 1 ∧ t = 1)) := by
  omega

theorem threeLargestRowsUseFourUnits (n units u₁ u₂ u₃ : Nat)
    (hn : 14 ≤ n) (hbudget : 2 * units + n ≤ 46)
    (havg : 24 + 2 * (u₁ + u₂ + u₃) ≤ 3 * units)
    (h₁ : 4 ≤ u₁) (h₂ : 4 ≤ u₂) (h₃ : 4 ≤ u₃) :
    n = 14 ∧ units = 16 ∧ u₁ = 4 ∧ u₂ = 4 ∧ u₃ = 4 := by
  omega

theorem twoLargestRowsUseFiveUnits (n units u₁ u₂ : Nat)
    (hn : 14 ≤ n) (hbudget : 2 * units + n ≤ 46)
    (havg : 28 + 2 * (u₁ + u₂) ≤ 3 * units)
    (h₁ : 5 ≤ u₁) (h₂ : 5 ≤ u₂) :
    n = 14 ∧ units = 16 ∧ u₁ = 5 ∧ u₂ = 5 := by
  omega

theorem unitOwnershipRequiresSixRows (owned rows : Nat)
    (hmarked : 12 ≤ owned) (hcapacity : owned ≤ 2 * rows) : 6 ≤ rows := by
  omega

theorem complementaryDegreesOfSixRows (h p q : Nat)
    (hh : h ≤ 6) (hp : p + h = 9) (hq : p + q = 6) (hq3 : 3 ≤ q) :
    h = 6 ∧ p = 3 ∧ q = 3 := by
  omega

theorem sevenLargeMixedRows (h p q : Nat)
    (hHighMin : 6 ≤ h) (hHighMax : h ≤ 7)
    (hp : p + h = 11) (hq : p + q = 7) (hThree : 3 ≤ q) :
    h = 7 ∧ p = 4 ∧ q = 3 := by
  omega

end BergeFulkerson.Round240
