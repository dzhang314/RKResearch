module

public import Init

@[expose] public section

namespace RKCert.Research.ERK12.StationaryPrefixBudget

theorem saturatedBackwardRankMarkerRefund
    (r k m eps prefixCount lateCore core localLoss : Nat)
    (hr : r ≤ 5) (hk : k ≤ 5) (heps : eps ≤ 1)
    (hRep : prefixCount + m + k + 1 = 19)
    (hLate : m = lateCore + eps)
    (hCore : core + lateCore ≤ 5 - r)
    (hLocal : localLoss ≤ 5 - k) :
    6 + r ≤ prefixCount - localLoss - core - 1 := by omega

theorem denseFloorNoLateKernels (earlier late : Nat)
    (hTotal : earlier + late = 5) (hFloor : 5 ≤ earlier) : late = 0 := by omega

theorem blockedMarkerPhysicalIndex (p earlier m eps : Nat)
    (hRep : earlier + m + 1 = 17) (hPhys : earlier + 1 ≤ p)
    (hNeutral : m = eps) (heps : eps ≤ 1) :
    (eps = 0 ∧ 17 ≤ p) ∨ (eps = 1 ∧ 16 ≤ p) := by omega

theorem accessoryDebit (L W : Nat) (hFull : W = 8) (hMissing : L < W) :
    L ≤ 7 := by omega

end RKCert.Research.ERK12.StationaryPrefixBudget
