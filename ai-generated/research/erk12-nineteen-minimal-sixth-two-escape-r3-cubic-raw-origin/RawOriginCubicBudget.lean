module

public import Init

@[expose] public section

namespace RKCert.Research.ERK12.RawOriginCubicBudget

theorem normalizedFirstMoment (a : Int) :
    30*(3*a+4)+20*(-12*a-12)+15*(10*a)+12*10=0 := by omega

theorem normalizedSecondMoment (a : Int) :
    20*(3*a+4)+15*(-12*a-12)+12*(10*a)+10*10=0 := by omega

theorem finiteDegrees :
    (List.sum [1,1,1,3,3,4,4,7,51] : Nat)=75 ∧ 15+60=75 ∧
    (252 : Int)%17 != 0 ∧ (924 : Int)%17 != 0 ∧ (3432 : Int)%17 != 0 ∧
    (4 : Int)%17 != 0 ∧ (5 : Int)%17 != 0 ∧ (10 : Int)%17 != 0 := by decide

theorem trueCosts :
    3+2=5 ∧ 5+1=6 ∧ 4+7=11 ∧ 4+4=8 ∧ 3+4=7 := by decide

end RKCert.Research.ERK12.RawOriginCubicBudget
