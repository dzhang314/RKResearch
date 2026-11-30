module

public import Init

@[expose] public section

namespace RKCert.Research.ERK12.UnifiedRankThreePole

def trueHeadGrades (hInThree : Bool) : List Nat :=
  if hInThree then [3,4,5] else [4,4,5]

theorem exactTwoHeadMarks :
    trueHeadGrades true = [3,4,5] ∧
    trueHeadGrades false = [4,4,5] := by decide

theorem offPoleAndMixedPayments :
    5+5+1=11 ∧ 4+5+1≤11 ∧ 1+4+6=11 ∧
    4+7=11 ∧ 5+7=12 ∧ 6+5=11 ∧ 5+4+2=11 ∧ 8>3+4 := by decide

theorem ordinaryNeutralTerm (b u z : Int) (hb : b=0) :
    b*(u*z)=0 := by simp [hb]

theorem paidDistinctLabels (k : Nat) (hk : 7 ≤ k) :
    6 ≤ k-1 := by omega

end RKCert.Research.ERK12.UnifiedRankThreePole
