module

public import Init

@[expose] public section

namespace RKCert.Research.ERK12.NonpolyGradeFiveBudget

theorem rankAlias :
    19-11=8 ∧ 19-3=16 ∧ 9+3+5=17 ∧ 16+1=17 := by decide

theorem fourPairs (m e : Nat) (hm : 12 ≤ m) (slots : m+e=16)
    (live : 4 ≤ e) : m=12 ∧ e=4 ∧ m-e=8 := by omega

theorem trueMarks :
    1+4+6=11 ∧ 1+8+2=11 ∧ 8+3=11 ∧ 4+4=8 := by decide

end RKCert.Research.ERK12.NonpolyGradeFiveBudget
