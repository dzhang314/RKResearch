module

public import Init

@[expose] public section

namespace RKCert.Research.ERK12.ActiveRationalPole

theorem equalMaskedReads (f u w₁ w₂ q : Int)
    (h₁ : f = u+w₁*q) (h₂ : f = u+w₂*q) :
    w₁*q = w₂*q := by omega

theorem actualMaskedGrades :
    3+4=7 ∧ 1+7≤11 ∧ 1+4+6=11 ∧
    3+1≤4 ∧ 4+1=5 ∧ 5+1=6 ∧ 4+7=11 ∧ 6+5=11 := by decide

theorem degreeGuards :
    8>3+4 ∧ 8>3+3 ∧ (3+1)-1=3 ∧
    5+4+2=11 ∧ 5-2=3 ∧ 6-2=4 := by decide

end RKCert.Research.ERK12.ActiveRationalPole
