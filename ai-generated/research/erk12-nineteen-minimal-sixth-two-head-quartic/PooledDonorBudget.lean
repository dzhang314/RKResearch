module

public import Init

@[expose] public section

namespace RKCert.Research.ERK12.PooledTwoHead

theorem gradeBudgets :
    3+3=6 ∧ 2+3=5 ∧ 2+2=4 ∧ 1+1+6≤11 ∧
    4+1+6=11 ∧ 7+4=11 := by decide

theorem invariantRank :
    7/2=3 ∧ 6+3=9 ∧ 9+7-1=15 ∧ 19-5=14 := by decide

theorem supportDegree (n : Nat) (hn : 5 ≤ n) :
    2 < n-2 := by omega

end RKCert.Research.ERK12.PooledTwoHead
