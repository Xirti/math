import Lean

namespace BergeFulkersonRound89

theorem nearbyAugmentCut (light heavy capacity remaining : Nat)
    (usedLight : light ≤ 5) (cutLimit : 6 ≤ capacity)
    (legalMass : light + 2 * heavy ≤ capacity)
    (remainder : remaining + light + heavy = capacity)
    (degreeParity : remaining % 2 = 1) (crossingParity : (light + heavy) % 2 = 1)
    (failure : remaining < 3) :
    capacity = 6 ∧ remaining = 1 ∧
      ((light = 4 ∧ heavy = 1) ∨ (light = 5 ∧ heavy = 0)) := by
  omega

theorem disjointTerminalSides (a b cross : Nat)
    (aEven : a % 2 = 0) (bEven : b % 2 = 0)
    (aEnds : a + cross ≤ 4) (bEnds : b + cross ≤ 4)
    (oddCapacity : 6 ≤ a + b + cross) :
    (a = 2 ∧ b = 2) ∨ (a = 2 ∧ b = 4) ∨
      (a = 4 ∧ b = 2) ∨ (a = 4 ∧ b = 4) := by
  omega

theorem sixteenVertexFiveShore (terminals internalHeavy : Nat)
    (ordinaryEnds : terminals + 2 * internalHeavy ≤ 5)
    (fiveCross : 4 ≤ terminals + 2 * internalHeavy)
    (terminalBound : terminals ≤ 4) :
    (internalHeavy = 0 ∧ terminals = 4) ∨
    (internalHeavy = 1 ∧ (terminals = 2 ∨ terminals = 3)) ∨
    (internalHeavy = 2 ∧ terminals ≤ 1) := by
  omega

theorem tenPointContractionSupport (selected lost support : Nat)
    (seven : selected = 7) (secondSlot : lost ≤ 3)
    (survives : support + lost ≥ selected) :
    4 ≤ support := by
  omega

theorem markedEndpoint (edgeWeight extMarked extInternal : Nat)
    (weightBound : edgeWeight ≤ 2) (extraCapacity : extMarked + extInternal ≤ 2)
    (critical : edgeWeight + extMarked + extInternal = 4) :
    edgeWeight = 2 ∧ extMarked + extInternal = 2 := by
  omega

end BergeFulkersonRound89
