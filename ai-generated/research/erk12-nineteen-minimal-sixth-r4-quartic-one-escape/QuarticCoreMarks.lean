module

public import Init

@[expose] public section

namespace RKCert.Research.ERK12.QuarticRankOneMarks

def headGrades : List Nat := [4,4,4,5]

def poleContrastGrades : List Nat := [4,4,5]

theorem actualGradeLedger :
    headGrades = [4,4,4,5] ∧ poleContrastGrades = [4,4,5] ∧
    2+4=6 ∧ 1+4+6=11 ∧ 4+1=5 ∧ 5+1=6 := by decide

theorem factorDegrees :
    2+5=7 ∧ 2+4=6 ∧ 3+4=7 ∧ 8>7 ∧ 13>7 ∧
    1+2=3 ∧ 3+2=5 := by decide

theorem nonPoleLabels (n : Nat) (hn : 7 ≤ n) :
    6 ≤ n-1 := by omega

end RKCert.Research.ERK12.QuarticRankOneMarks
