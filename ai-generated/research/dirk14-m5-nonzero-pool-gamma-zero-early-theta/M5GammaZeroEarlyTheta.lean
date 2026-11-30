module

public import Init

@[expose] public section

namespace RKResearch.DIRK14.M5GammaZeroEarlyTheta

open Lean.Grind

theorem twoSourceQuadratic {K : Type} [CommRing K]
    (a u z : K) (half : z*a=u) :
    z*(a*a)-u*u=u*(a-u) := by
  calc
    _ = (z*a)*a-u*u := by grind only
    _ = _ := by rw [half]; grind only

theorem clearedTwoProperTap {K : Type} [CommRing K]
    (n u a T : K)
    (r₁ : (2:K)*(a*n+T)=a*a)
    (r₂ : (3:K)*(a*a*n+u*T)=a*a*a) :
    (6:K)*(a-u)*T=a*a*a := by
  calc
    _ = -(2:K)*((3:K)*(a*a*n+u*T))+(3:K)*a*((2:K)*(a*n+T)) := by grind only
    _ = _ := by rw [r₂,r₁]; grind only

theorem localLeakDies {K : Type} [CommRing K]
    (l y u : K) (pivot : l*u=1) (observed : y*l=0) : y=0 := by
  calc
    y = y*(l*u) := by rw [pivot]; grind only
    _ = (y*l)*u := by grind only
    _ = 0 := by rw [observed]; grind only

end RKResearch.DIRK14.M5GammaZeroEarlyTheta

#print axioms RKResearch.DIRK14.M5GammaZeroEarlyTheta.twoSourceQuadratic
#print axioms RKResearch.DIRK14.M5GammaZeroEarlyTheta.clearedTwoProperTap
#print axioms RKResearch.DIRK14.M5GammaZeroEarlyTheta.localLeakDies
