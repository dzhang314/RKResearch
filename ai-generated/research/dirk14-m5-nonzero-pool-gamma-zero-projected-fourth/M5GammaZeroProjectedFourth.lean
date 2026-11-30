module

public import Init

@[expose] public section

namespace RKResearch.DIRK14.M5GammaZeroProjectedFourth

open Lean.Grind

theorem eliminateLinearHead {K : Type} [CommRing K]
    (l t x F G : K) (root : l*x+t=0) (fit : G=x*F) :
    l*G+t*F=0 := by
  calc
    _ = (l*x+t)*F := by rw [fit]; grind only
    _ = 0 := by rw [root]; grind only

theorem forbiddenSourceFactor {K : Type} [CommRing K]
    (x m l t j B inv : K)
    (fit : (x-m)*(l*x+t)= -B*j) (bad : B=0) (guard : (x-m)*inv=1) :
    l*x+t=0 := by
  calc
    l*x+t = ((x-m)*inv)*(l*x+t) := by rw [guard]; grind only
    _ = ((x-m)*(l*x+t))*inv := by grind only
    _ = 0 := by rw [fit,bad]; grind only

theorem fixedCompanion {K : Type} [CommRing K]
    (s₀ s₁ m l t : K) (center : s₁=s₀*m)
    (q : l*s₁+t*s₀=0) : s₀*(l*m+t)=0 := by
  rw [center] at q
  calc
    _ = l*(s₀*m)+t*s₀ := by grind only
    _ = 0 := q

end RKResearch.DIRK14.M5GammaZeroProjectedFourth

#print axioms RKResearch.DIRK14.M5GammaZeroProjectedFourth.eliminateLinearHead
#print axioms RKResearch.DIRK14.M5GammaZeroProjectedFourth.forbiddenSourceFactor
#print axioms RKResearch.DIRK14.M5GammaZeroProjectedFourth.fixedCompanion
