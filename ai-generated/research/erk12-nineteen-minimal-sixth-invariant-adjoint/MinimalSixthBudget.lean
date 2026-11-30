module

public import Init

@[expose] public section

namespace RKCert.Research.ERK12.MinimalSixthBudget

theorem invariantAdjointCannotPaySixPrimitives (r z : Nat)
    (hW : r = 6) (hZ : z = 8) (hGain : r + 3 ≤ z) : False := by omega

theorem secondRoomEarlyRevealRefund
    (r m e q lateCore core p : Nat)
    (hr : r ≤ 5) (hRep : p + m + 1 = 17)
    (hLate : m ≤ lateCore + e + q)
    (hCore : core + lateCore ≤ 5 - r) :
    9 + r ≤ (p - core - 2) + e + q := by omega

theorem fewerThanTwoLateExtraLabelsPayRealCuts
    (r lower e q : Nat) (he : e ≤ 1) (hq : q ≤ 1)
    (hRefund : 9 + r ≤ lower + e + q) : 6 + r ≤ lower := by omega

theorem manyLateExtraLabelsContradictLocalHeadCount
    (r e q reveals : Nat) (he : e ≤ 1) (hCount : q ≤ r + 2)
    (hRefund : 9 + r ≤ reveals + e + q)
    (hUpper : reveals ≤ 5 + (r + 2 - q)) : False := by omega

theorem trueInvariantRoomMarkerDegree (j : Nat) (h : j ≤ 5) :
    5 + (j + 1) ≤ 11 := by omega

end RKCert.Research.ERK12.MinimalSixthBudget
