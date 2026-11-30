module

public import Init

@[expose] public section

namespace RKResearch.DIRK14.M5GammaZeroProjectedThird

open Lean.Grind

theorem subtractLocalizedScalar {K : Type} [CommRing K]
    (n e u v t j g L Q o : K)
    (model : n=u*j+v*g+L*o)
    (projected : e=n-L*Q)
    (dropped : j=t) :
    e=u*t+v*g+L*(o-Q) := by
  rw [projected,model,dropped]; grind only

theorem interpolationFactor {K : Type} [CommRing K]
    (x a k p r u card : K)
    (h : u=k*(a-x)) (c : card=p*r) :
    card*u = -k*((x-a)*p)*r := by
  rw [h,c]; grind only

end RKResearch.DIRK14.M5GammaZeroProjectedThird

#print axioms RKResearch.DIRK14.M5GammaZeroProjectedThird.subtractLocalizedScalar
#print axioms RKResearch.DIRK14.M5GammaZeroProjectedThird.interpolationFactor
