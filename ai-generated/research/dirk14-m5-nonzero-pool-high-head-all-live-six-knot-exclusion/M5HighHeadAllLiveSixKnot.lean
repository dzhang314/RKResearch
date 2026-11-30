module

public import Init

@[expose] public section

namespace RKResearch.DIRK14.M5HighHeadAllLiveSixKnot

open Lean.Grind

theorem syntheticClean {K : Type} [CommRing K]
    (a b c v₁ v₂ v₃ z₁ z₂ z₃ J T L o₁ o₂ o₃ : K)
    (one : a+b+c=1)
    (head : a*v₁+b*v₂+c*v₃=0) (localRead : a*z₁+b*z₂+c*z₃=0)
    (h₁ : o₁=J+v₁*T+z₁*L) (h₂ : o₂=J+v₂*T+z₂*L)
    (h₃ : o₃=J+v₃*T+z₃*L) : a*o₁+b*o₂+c*o₃=J := by
  calc
    a*o₁+b*o₂+c*o₃ = (a+b+c)*J+(a*v₁+b*v₂+c*v₃)*T+(a*z₁+b*z₂+c*z₃)*L := by
      rw [h₁, h₂, h₃]
      grind only
    _ = J := by rw [one, head, localRead]; grind only

theorem exactSourceSplit {K : Type} [CommRing K]
    (wℓ wH P Pinv p h : K) (unit : Pinv*P=1) :
    (wℓ-wH*Pinv)*p+(wH*Pinv)*(p+P*h)=wℓ*p+wH*h := by
  calc
    _ = wℓ*p+wH*(Pinv*P)*h := by grind only
    _ = _ := by rw [unit]; grind only

theorem matchedDegreeFiveShape {K : Type} [CommRing K]
    (y θ P F z u v J b M L B T g h headCoefficient : K)
    (factor : F=0)
    (scalar : u=b*(y*(y-θ)*(P-z*F)))
    (headed : v=M*y*(y-θ))
    (scale : M=b*P)
    (sout : B=b*J+M*T+L*g) (hout : h=M*headCoefficient)
    (outEq : B=h) : u=v ∧ b*J+M*(T-headCoefficient)+L*g=0 := by
  constructor
  · rw [scalar, headed, factor, scale]
    grind only
  · grind only

theorem headCoefficientFromLocalRank {K : Type} [CommRing K]
    (a b c v₁ v₂ v₃ z₁ z₂ z₃ J T G : K)
    (scalar : a+b+c=0)
    (head : a*v₁+b*v₂+c*v₃=1) (localRead : a*z₁+b*z₂+c*z₃=0)
    (h₁ : J+v₁*T+z₁*G=0) (h₂ : J+v₂*T+z₂*G=0)
    (h₃ : J+v₃*T+z₃*G=0) : T=0 := by
  calc
    T = (a+b+c)*J+(a*v₁+b*v₂+c*v₃)*T+(a*z₁+b*z₂+c*z₃)*G := by
      rw [scalar, head, localRead]
      grind only
    _ = a*(J+v₁*T+z₁*G)+b*(J+v₂*T+z₂*G)+c*(J+v₃*T+z₃*G) := by grind only
    _ = 0 := by rw [h₁,h₂,h₃]; grind only

theorem linearLateLabel {K : Type} [CommRing K]
    (b c d e z : K) (h₁ : c=z*b) (h₂ : e=z*d) :
    b*e-d*c=0 := by
  rw [h₁, h₂]
  grind only

end RKResearch.DIRK14.M5HighHeadAllLiveSixKnot

#print axioms RKResearch.DIRK14.M5HighHeadAllLiveSixKnot.syntheticClean
#print axioms RKResearch.DIRK14.M5HighHeadAllLiveSixKnot.exactSourceSplit
#print axioms RKResearch.DIRK14.M5HighHeadAllLiveSixKnot.matchedDegreeFiveShape
#print axioms RKResearch.DIRK14.M5HighHeadAllLiveSixKnot.headCoefficientFromLocalRank
#print axioms RKResearch.DIRK14.M5HighHeadAllLiveSixKnot.linearLateLabel
