module

public import Init

@[expose] public section

namespace RKCert.Research.ERK12.AlignedSmallBudget

theorem commonNextGrade (n : Nat) (h : n = 3 ∨ n = 4) :
    4 ≤ n+1 := by omega

theorem reverseCosts :
    1+1=2 ∧ 2+1=3 ∧ 3+1=4 ∧ 3+1+1=5 := by decide

theorem invariantCount : 2+1+1=4 ∧ 2+2+1=5 ∧ 4<5 := by decide

theorem squareHullPaid (labels : Nat) (h : labels ≤ 4) :
    2*labels ≤ 8 ∧ 2*labels+1 ≤ 12 := by omega

end RKCert.Research.ERK12.AlignedSmallBudget
