module

public import Init

@[expose] public section

namespace RKCert.Research.ERK12.CyclicFullFoldBudget

theorem availableResidualPools (raw live pools : Nat)
    (hSlots : raw + live ≤ 5) (hTerminal : 1 ≤ live)
    (hPools : pools ≤ raw + live / 2) : pools ≤ 4 := by omega

theorem fivePositionsAtNextPaidGrade (g s : Nat) (hg : g = 7)
    (hSupport : s ≤ 5) : g + (s - 1) ≤ 11 := by omega

theorem originalRevealDebit (r d e earlyCore lateCore : Nat)
    (hr : r ≤ 5) (hEarly : e + d + 6 = 19)
    (hRefund : d ≤ lateCore + 1) (hCore : earlyCore + lateCore ≤ 5 - r) :
    6 + r ≤ e - earlyCore - 1 := by omega

end RKCert.Research.ERK12.CyclicFullFoldBudget
