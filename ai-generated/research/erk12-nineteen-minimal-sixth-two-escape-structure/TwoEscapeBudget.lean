module

public import Init

@[expose] public section

namespace RKCert.Research.ERK12.TwoEscapeBudget

theorem rankCuts (n : Nat) (hn : n = 19) :
    n-4 = 15 ∧ n-3 = 16 ∧ n-2 = 17 ∧ n-1 = 18 := by omega

theorem degreeDensity (r d : Nat) (hr : 2 ≤ r ∧ r ≤ 5) (hd : d ≤ 3) :
    max 7 (d+r+1) ≤ 9 ∧
    max 6 (d+r) + 1 = max 7 (d+r+1) ∧
    14 - max 7 (d+r+1) - (5-r) = min (r+1) (7-d) + 1 := by
  omega

theorem rankThreeDensity (d : Nat) (hd : d ≤ 3) :
    max 7 (d+3+1) + 5 = 12 ∧ 14-max 7 (d+3+1) = 7 := by omega

theorem twoLiveNotEnough (a d : Nat) (hd : d ≤ 3) (h : 8 < d+2*a) :
    3 ≤ a := by omega

theorem trueCosts :
    4+7 = 11 ∧ 1+5+5 = 11 ∧ 5+6 = 11 ∧
    1+4+6 = 11 ∧ 4+7 = 11 := by decide

end RKCert.Research.ERK12.TwoEscapeBudget
