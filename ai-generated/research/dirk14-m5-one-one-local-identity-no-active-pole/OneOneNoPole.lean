module

public import Init

@[expose] public section

namespace RKResearch.DIRK14.M5.OneOneNoPole

open Lean.Grind
variable {K : Type} [CommRing K]

theorem presentCompensation
    (k l z b beta p d w r s : K)
    (dev : k*l^3*z=(b-beta)*p*d)
    (res : w*d=k*l^2)
    (cut : w*r= -(b*s)) :
    k*l^2*(l*z*s+p*r)= -(beta*p*d*s) := by
  calc
    k*l^2*(l*z*s+p*r) = (k*l^3*z)*s + (w*d)*p*r := by
      rw [res]
      grind only
    _ = -(beta*p*d*s) := by
      rw [dev]
      grind only

theorem missingCompensation
    (k l z beta d s : K)
    (dev : k*l^3*z= -(beta*d)) :
    k*l^2*(l*z*s)= -(beta*d*s) := by
  grind only

end RKResearch.DIRK14.M5.OneOneNoPole

#print axioms RKResearch.DIRK14.M5.OneOneNoPole.presentCompensation
#print axioms RKResearch.DIRK14.M5.OneOneNoPole.missingCompensation

