module

public import Init

@[expose] public section

namespace RKCert.Research.ERK12.SingletonPoleBudget

theorem gradeSpend :
    4+6=10 ∧ 1+4+6=11 ∧ 4+1+1=6 ∧ 4+2+1=7 ∧
    4+7=11 ∧ 7+4=11 := by decide

theorem compensatedPrefix {k p x : Nat} (hk : k < p) (hp : p < x) :
    ¬ x < k ∧ ¬ x < p := by omega

theorem firstPeerHasNoLaterDonor {k donor : Nat} (first : k < donor) :
    ¬ donor < k := by omega

end RKCert.Research.ERK12.SingletonPoleBudget
