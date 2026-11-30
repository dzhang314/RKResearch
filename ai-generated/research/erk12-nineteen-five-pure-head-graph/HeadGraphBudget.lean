module

public import Init

@[expose] public section

namespace RKCert.Research.ERK12.HeadGraphBudget

theorem atMostOneInvariantGain (f5 f6 joined gain : Nat)
    (hGap : f6 = f5 + 2) (hJoin : joined = f5 + gain)
    (hNotInvariant : joined < f6) : gain ≤ 1 := by omega

theorem exactGraphGrowth (core q r : Nat) (hShadow : q = core + 1)
    (hFifth : core + r = 5) : q + (r + 1) = 7 := by omega

theorem causalFoldRevealDebit (r e d eCore lCore : Nat)
    (hr : r ≤ 5) (hShape : e + d + 6 = 19)
    (hRebate : d ≤ lCore + 1) (hCore : eCore + lCore ≤ 5 - r) :
    6 + r ≤ e - eCore - 1 := by omega

end RKCert.Research.ERK12.HeadGraphBudget
