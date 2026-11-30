module

public import Init

@[expose] public section

namespace RKCert.Research.ERK12.MinimumFullFoldBudget

theorem fewRawSuccessorsAtMostThreePools (a l q : Nat)
    (hRaw : a ≤ 2) (hPossible : a + l ≤ 5) (hPools : q ≤ a + l / 2) :
    q ≤ 3 := by omega

theorem allOthersRawLeavesDistinctProtectedPair (a l q : Nat)
    (hRaw : 3 ≤ a) (hProtected : 2 ≤ l) (hPossible : a + l ≤ 5)
    (hDistinctPairPools : q ≤ a) : a = 3 ∧ l = 2 ∧ q ≤ 3 := by omega

theorem optionalTerminalFallBack (support : Nat)
    (hFloor : 17 ≤ support) (hBeforeLastTwo : support < 18) :
    support = 17 := by omega

end RKCert.Research.ERK12.MinimumFullFoldBudget
