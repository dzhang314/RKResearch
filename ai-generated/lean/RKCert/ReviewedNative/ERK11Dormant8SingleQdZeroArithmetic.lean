module

/-! Rank-safe two-state intercept algebra and the new whole-field contrast. -/@[expose] public section
namespace RKResearch.ERK11Dormant8SingleQdZeroArithmetic
open Lean.Grind

theorem twoStateInterceptNoPlateauPivot {R : Type} [CommRing R]
    (b₁ b₂ f₁ f₂ g h : R) :
    (b₁*f₁^2+b₂*f₂^2)*(b₁*(g+h*f₁)+b₂*(g+h*f₂))-
      (b₁*f₁+b₂*f₂)*(b₁*(g+h*f₁)*f₁+b₂*(g+h*f₂)*f₂) =
      g*((b₁+b₂)*(b₁*f₁^2+b₂*f₂^2)-(b₁*f₁+b₂*f₂)^2) := by
  grind

theorem singlePlateauProjectionDegree :
    72+2*2+3*2+4*3+4*5+8*130+9*2+12+12*3+12*3+12*14+15*3+
      18*2+24+36*2+44+48+56+57*6+1149=(3240:Nat) := by decide

theorem wholeFieldRankResidues :
    ((15+45*25 : Int)%47)=12 ∧ ((7+38*19 : Int)%47)=24 := by decide

end RKResearch.ERK11Dormant8SingleQdZeroArithmetic
#print axioms RKResearch.ERK11Dormant8SingleQdZeroArithmetic.twoStateInterceptNoPlateauPivot
#print axioms RKResearch.ERK11Dormant8SingleQdZeroArithmetic.singlePlateauProjectionDegree
#print axioms RKResearch.ERK11Dormant8SingleQdZeroArithmetic.wholeFieldRankResidues
