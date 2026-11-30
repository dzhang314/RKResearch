module

/-! Cleared left-zero plateau read with no plateau-value or right reciprocal division. -/@[expose] public section
namespace RKResearch.ERK11Dormant8SingleQaZeroArithmetic
open Lean.Grind

theorem leftZeroPlateauCompact {R : Type} [CommRing R]
    (v hL hR a d s z E P Xr G b k : R)
    (hMom : v*hL*hR*(a-s)*(a-z)*a*b*k*E = G*a*(a-1)*P^2)
    (hShape : b*k*Xr*hR = -P*(1-a)^2*(a-d)) :
    (v*hL*(1-a)*(a-d)*(a-s)*(a-z)*E-G*P*Xr)*(a*(1-a)*P) = 0 := by
  have h : (v*hL*(a-s)*(a-z)*a*E)*(-P*(1-a)^2*(a-d))
                = G*a*(a-1)*P^2*Xr := by
    calc
      _ = (v*hL*(a-s)*(a-z)*a*E)*(b*k*Xr*hR) := by rw [hShape]
      _ = (v*hL*hR*(a-s)*(a-z)*a*b*k*E)*Xr := by grind
      _ = _ := by rw [hMom]
  calc
    _ = -((v*hL*(a-s)*(a-z)*a*E)*(-P*(1-a)^2*(a-d)) -
          G*a*(a-1)*P^2*Xr) := by grind
    _ = 0 := by rw [h] <;> grind

theorem leftPairChargeWhenSecondZero {R : Type} [CommRing R]
    (b₁ b₂ f₁ f₂ c m : R) (h : b₁*f₁^2+b₂*f₂^2=0) :
    b₁*(c+m*f₁)*f₁+b₂*(c+m*f₂)*f₂ = c*(b₁*f₁+b₂*f₂) := by
  calc
    _ = c*(b₁*f₁+b₂*f₂)+m*(b₁*f₁^2+b₂*f₂^2) := by grind
    _ = _ := by rw [h] <;> grind

theorem exactProjectionDegree :
    148+4+4*4+4*8+8*130+11*3+11*4+12*7+18*2+48+57*6+66+120+1181
      = (3194:Nat) ∧ 20*84+98*16 = (3248:Nat) := by decide

theorem bothAffineRankResiduesAtZeroReciprocal :
    ((15+7*39 : Int)%47)=6 ∧ ((33+43*0 : Int)%47)=33 := by decide

theorem bothAffineRankResiduesAtStrictPlace :
    ((27+20*24 : Int)%61)=19 ∧ ((25+5*49 : Int)%61)=26 := by decide

end RKResearch.ERK11Dormant8SingleQaZeroArithmetic
#print axioms RKResearch.ERK11Dormant8SingleQaZeroArithmetic.leftZeroPlateauCompact
#print axioms RKResearch.ERK11Dormant8SingleQaZeroArithmetic.leftPairChargeWhenSecondZero
#print axioms RKResearch.ERK11Dormant8SingleQaZeroArithmetic.exactProjectionDegree
#print axioms RKResearch.ERK11Dormant8SingleQaZeroArithmetic.bothAffineRankResiduesAtZeroReciprocal
#print axioms RKResearch.ERK11Dormant8SingleQaZeroArithmetic.bothAffineRankResiduesAtStrictPlace
