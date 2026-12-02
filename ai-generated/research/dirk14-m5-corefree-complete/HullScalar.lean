module

public import Init

@[expose] public section

namespace RKResearch.DIRK14.M5.Hull
open Lean.Grind
variable {K : Type} [CommRing K]

theorem prefixClear (mu nu k p k0 p0 : K) (h : mu*k+nu*p=0) :
    mu*(p0*k-k0*p)=-(nu*p0+mu*k0)*p := by
  calc
    _ = p0*(mu*k+nu*p)-(nu*p0+mu*k0)*p := by grind only
    _ = _ := by rw [h]; grind only

end RKResearch.DIRK14.M5.Hull
#print axioms RKResearch.DIRK14.M5.Hull.prefixClear
