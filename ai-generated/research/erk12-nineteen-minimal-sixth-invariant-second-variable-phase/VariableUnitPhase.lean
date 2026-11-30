module

public import Init

@[expose] public section

namespace RKCert.Research.ERK12.VariableUnitPhase

theorem squarePayment (g : Nat) (h : g ≤ 4) : 2*g+2 ≤ 11 := by omega

theorem cubicPayment (g : Nat) (h : g ≤ 3) : 3*g+2 ≤ 11 := by omega

theorem binaryGrade (g a b more : Nat)
    (range1 : g ≤ a) (range2 : 11-g ≤ b) (small : g ≤ 4)
    (cost : a+b+more ≤ 11) :
    a=g ∧ b=11-g ∧ more=0 := by omega

theorem oneHighFactor (g a b : Nat) (small : g ≤ 4)
    (aHigh : 11-g ≤ a) (bHigh : 11-g ≤ b) : 11 < a+b := by omega

theorem unitPhaseContrast (uᵢ uₚ k sᵢ sₚ : Int)
    (neutral : uᵢ+k*uₚ=0) :
    uᵢ*sᵢ+k*uₚ*sₚ=uᵢ*(sᵢ-sₚ) := by grind

end RKCert.Research.ERK12.VariableUnitPhase
