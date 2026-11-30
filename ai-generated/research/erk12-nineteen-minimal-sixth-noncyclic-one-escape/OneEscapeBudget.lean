module

public import Init

@[expose] public section

namespace RKCert.Research.ERK12.NoncyclicOneEscape

theorem realSingleMark (j k : Nat) (h₁ : j ≤ k) (h₂ : k ≤ 4) :
    j + (5-k) ≤ 5 ∧ k + (5-k) = 5 := by omega

theorem clockAndGradeBudgets :
    1+5+5=11 ∧ 1+3+7=11 ∧ 1+4+6=11 ∧ 7+4=11 ∧
    7-1 > 5 ∧ 7-2 > 4 ∧ 9 > 3+5 ∧ 8+1+6=15 ∧
    19-5=14 ∧ 2*10>19 := by decide

theorem localizedMarkGrade (d : Nat) (hd : d ≤ 4) :
    d+1 ≤ 5 := by omega

end RKCert.Research.ERK12.NoncyclicOneEscape
