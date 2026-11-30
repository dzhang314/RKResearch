module

public import Init

@[expose] public section

namespace RKResearch.DIRK14.M5GridEscapeClassification

open Lean.Grind

variable {R : Type} [CommRing R]

theorem localSquareRefund (v w P z nu alpha : R)
    (hv : v=w+alpha*z) (hs : v*v=w*P+nu*z) :
    v*v-P*v=(nu-alpha*P)*z := by
  grind only

theorem threeAmplitudeVisibility (s t P : R) :
    (s+t-P)*P-s*t= -(P-s)*(P-t) := by
  grind only

theorem unmatchedTwoAnchoredCuts (a theta g y : R) :
    (a^4+12*theta*g*(y-a))-theta*(2*a^3+12*g*(y-a)) =
      a^3*(a-2*theta) := by
  grind only

theorem causalSlopeRefund (W e sigma p thetaY a : R) :
    W*(e-sigma*p*thetaY)+sigma*W*(thetaY-a)*p =
        W*(e-sigma*p*a) := by
  grind only

theorem slopeOutputZeroBefore (W y a sigma x : R) (h : W=0 ∨ y=a) :
    sigma*W*(y-a)*x=0 := by
  grind only

theorem affineThreeSamples (a b c f₀ f₁ : R) :
    (f₀+f₁*a)*(c-b)-(f₀+f₁*b)*(c-a)+(f₀+f₁*c)*(b-a)=0 := by
  grind only

theorem exactGradeArithmetic :
    (5:Nat)+4=9 ∧ 4+1=5 ∧
    3-3=0 ∧ 4-3=1 ∧ 5-3=2 ∧
    720*5=3600 ∧ 3+4=7 := by decide

end RKResearch.DIRK14.M5GridEscapeClassification

#print axioms RKResearch.DIRK14.M5GridEscapeClassification.localSquareRefund
#print axioms RKResearch.DIRK14.M5GridEscapeClassification.threeAmplitudeVisibility
#print axioms RKResearch.DIRK14.M5GridEscapeClassification.unmatchedTwoAnchoredCuts
#print axioms RKResearch.DIRK14.M5GridEscapeClassification.causalSlopeRefund
#print axioms RKResearch.DIRK14.M5GridEscapeClassification.affineThreeSamples
