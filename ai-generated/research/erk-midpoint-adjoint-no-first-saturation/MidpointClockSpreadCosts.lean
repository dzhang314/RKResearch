module

public import Init

@[expose] public section

namespace RKResearch.ERK.MidpointClockSpread

theorem originalProductCap (n : Nat) (hn : 1 ≤ n) :
    n + (n - 1) = 2*n - 1 := by omega

theorem localizationMomentCap (n j : Nat) (hj : j+1 ≤ n) :
    n+j ≤ 2*n-1 := by omega

theorem hermitePrimitiveCap (n : Nat) :
    2*(n/2) ≤ n ∧ 2*(n/2)+1 > 2*(n/2) := by omega

theorem widthNineteenActualRank (w e : Nat)
    (hs : w+e = 19) (he : e = 14) : w = 5 := by omega

theorem quarticOneEscapeCap (w quartic spread : Nat)
    (hw : w = 5) (hq : quartic = 4)
    (hlo : w+1 ≤ spread) (hhi : spread ≤ w+(w-quartic)) :
    spread = 6 := by omega

theorem actualCoreSupportBudget (q core : Nat)
    (hc : q+core = 5) (hq : 2 ≤ q) : core ≤ 3 := by omega

end RKResearch.ERK.MidpointClockSpread
