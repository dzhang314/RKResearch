module

public import Init

@[expose] public section

namespace RKResearch.DIRK14.M5.OverlapIdentity

open Lean.Grind
variable {K : Type} [CommRing K]

theorem clearedPoleProduct
    (eta A B q t s beta w : K)
    (fwd : w*A= -(q*t))
    (rev : eta*B=beta*s*w) :
    eta*A*B= -(beta*q*t*s) := by
  grind only

end RKResearch.DIRK14.M5.OverlapIdentity

#print axioms RKResearch.DIRK14.M5.OverlapIdentity.clearedPoleProduct
