module

public import Init

@[expose] public section

namespace RKCert.Research.ERK12.CyclicCoreBudget

theorem localGradeTenIsPaid (g : Nat) (h : g ≤ 10) :
    g + 1 ≤ 11 := by omega

theorem ordinaryAndAdjointTwoAmplitudeTests :
    2 + 4 + 4 = 10 ∧ 1 + 10 = 11 := by decide

theorem cubicHeadShiftIsPaid (d k : Nat) (hd : d ≤ 3) (hk : k ≤ 2) :
    d + k ≤ 5 ∧ 3 + k ≤ 5 := by omega

theorem headFactorDegreeBudget (p r N : Nat)
    (hp : p ≤ 3) (hr : r ≤ 4) (hN : 9 ≤ N) :
    p + r < N ∧ 6 < N := by omega

theorem localDegreeStrippingWithSevenLabels (d n : Nat)
    (hd : d ≤ 5) (hn : 7 ≤ n) : d + 1 < n := by omega

end RKCert.Research.ERK12.CyclicCoreBudget
