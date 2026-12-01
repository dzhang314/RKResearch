module

public import Init

@[expose] public section

namespace RKCert.Research.ERK12.FiveLabelBudget

theorem reducedRanks : 19 - 5 = 14 ∧ 6 + (5-4) - 5 = 2 := by decide

theorem geometricMismatch : (8 : Int) - 9 = -1 ∧ 1*72 = 72 := by decide

theorem primitiveDegrees :
    2+2-1=3 ∧ 1+2-1=2 ∧ 1+2+2-1=4 ∧ 1+2+2=5 := by decide

theorem actualOrdinaryMomentGrades :
    5+1=6 ∧ 6+1≤11 ∧ 4+7=11 ∧ 5+6=11 := by decide

theorem oneRowShortOrBetter (r m k : Nat) (hm : m ≤ 13)
    (hu : m-k ≤ 5-r) (hr : r ≤ 5) (hk : k ≤ 2) (hkm : k ≤ m) :
    (13-m)-(5-r-(m-k))-1 ≥ 5+r := by omega

end RKCert.Research.ERK12.FiveLabelBudget
