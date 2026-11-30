module

public import Init

@[expose] public section

namespace RKCert.Research.ERK12.LocalizedRankTwoPole

theorem truePoleBudget (accessory : Nat) (ha : accessory ≤ 3) :
    accessory+4+4 ≤ 11 ∧ accessory+(3+4) ≤ 11 := by omega

theorem physicalAndMarkedGrades :
    3+1=4 ∧ 4+6≤11 ∧ 1+4+6=11 ∧ 8>3+4 ∧
    4+4+4=12 ∧ 5+1=6 := by decide

theorem contrastPair (weight : Int) : weight + -weight = 0 := by omega

end RKCert.Research.ERK12.LocalizedRankTwoPole
