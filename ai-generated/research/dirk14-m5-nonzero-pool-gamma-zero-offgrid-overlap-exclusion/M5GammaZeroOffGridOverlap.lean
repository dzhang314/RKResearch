module

public import Init

@[expose] public section

namespace RKResearch.DIRK14.M5GammaZeroOffGridOverlap

open Lean.Grind

theorem twoAmplitudeQuadratic {K : Type} [CommRing K]
    (z a b : K) (atRoot : (z-a)*(z-b)=0) : z*z=(a+b)*z-a*b := by
  grind only

theorem nonzeroGuardedProduct {K : Type} [CommRing K]
    (d q u v a b : K) (id : d*u=1) (iq : q*v=1) (zero : d*q*(a*b)=0) :
    a*b=0 := by
  calc
    a*b = (d*u)*(q*v)*(a*b) := by rw [id,iq]; grind only
    _ = (d*q*(a*b))*(u*v) := by grind only
    _ = 0 := by rw [zero]; grind only

theorem constantMatchesHead {K : Type} [CommRing K]
    (R P i : K) (unit : R*i=1) (sq : R*R-P*R=0) : R=P := by
  have h : (R-P)*R=0 := by grind only
  have h' : R-P=0 := by
    calc
      R-P = (R-P)*(R*i) := by rw [unit]; grind only
      _ = ((R-P)*R)*i := by grind only
      _ = 0 := by rw [h]; grind only
  grind only

end RKResearch.DIRK14.M5GammaZeroOffGridOverlap

#print axioms RKResearch.DIRK14.M5GammaZeroOffGridOverlap.twoAmplitudeQuadratic
#print axioms RKResearch.DIRK14.M5GammaZeroOffGridOverlap.nonzeroGuardedProduct
#print axioms RKResearch.DIRK14.M5GammaZeroOffGridOverlap.constantMatchesHead
