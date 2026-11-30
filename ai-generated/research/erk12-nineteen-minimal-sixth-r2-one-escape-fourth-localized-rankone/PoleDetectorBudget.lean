module

public import Init

@[expose] public section

namespace RKCert.Research.ERK12.PoleDetectorBudget

theorem paid :
    4+6=10 ∧ 4+1+1=6 ∧ 4+2+1=7 ∧ 7+4=11 ∧ 4+7=11 := by decide

theorem poleRanks :
    13-1=12 ∧ 13-2=11 ∧ 19-12-1=6 ∧ 19-11-2=6 ∧ 6-3=3 := by decide

theorem laterDonorCannotRead {recv maxRead donor : Nat}
    (hs : recv ≤ maxRead) (hl : maxRead < donor) :
    ¬ donor < recv := by omega

theorem beforeDetector {donor x detector : Nat}
    (causal : donor < x) (xEarlier : x < detector) :
    donor < detector := Nat.lt_trans causal xEarlier

end RKCert.Research.ERK12.PoleDetectorBudget
