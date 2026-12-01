module

public import Init

@[expose] public section

namespace RKCert.Research.ERK12.EarlierAlignedBudget

theorem genuineGrades : 2+2=4 ∧ 2+3=5 ∧ 4+1=5 := by decide

theorem invariantGap : (5:Nat)-4=1 ∧ 1<2 := by decide

theorem poleCount (n extra : Nat) (hn : n=4) (he : extra≤1)
    (rank : n+extra≥5) : extra=1 ∧ n+extra=5 := by omega

theorem polynomialGauge (degree : Nat) (h : degree≤3) :
    degree-1≤2 := by omega

end RKCert.Research.ERK12.EarlierAlignedBudget
