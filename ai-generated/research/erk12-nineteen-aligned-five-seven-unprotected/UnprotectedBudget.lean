module

public import Init

@[expose] public section

namespace RKResearch.ERK12.AlignedFiveSevenUnprotected

theorem actualRevealCap (r rankLoss coreLoss : Nat)
    (hRank : rankLoss ≤ 5) (hCore : coreLoss + r ≤ 5) :
    6 + r ≤ 17 - rankLoss - coreLoss - 1 := by omega

theorem affineProductOneHonestFactor (g h : Nat)
    (hcap : g + h ≤ 11) : g ≤ 5 ∨ h ≤ 5 := by omega

theorem actualTerminalPayment :
    5 + 6 = 11 ∧ 6 + 5 = 11 ∧ 6 + (1 + 4) = 11 := by decide

end RKResearch.ERK12.AlignedFiveSevenUnprotected
