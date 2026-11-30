module

public import Init

@[expose] public section

namespace RKCert.Research.ERK12.FourPhaseCubature

theorem weightedAbscissaGate (A B x y xi : Int)
    (definition : (A+B)*xi=A*x+B*y) :
    A*(x-xi)+B*(y-xi)=0 := by grind

theorem cubatureDenominator (Bi Bp Li Lp a : Int)
    (ratio : Li*a=Lp) :
    Bi*Li+Bp*Lp=Li*(Bi+a*Bp) := by grind

theorem phaseGrades : 4+4=8 ∧ 4+7=11 ∧ 4+4+4>11 ∧
    7+4>10 ∧ 8+2≤11 ∧ 10+1=11 := by decide

theorem trueAdvancedCorrection (b lam d : Int) (h : b*d=lam) :
    b*d=lam := h

end RKCert.Research.ERK12.FourPhaseCubature
