module

public import Init

@[expose] public section

namespace RKResearch.DIRK14.M5.SilentActiveSeventh

open Lean.Grind
variable {K : Type} [CommRing K]

/-- At a root of the exact scalar support hull, the differential
moment test leaves only the derivative times the nodal factor. -/
theorem derivativeAtRoot (x t s f fp r rp : K) (hf : f=0) :
    (x-t)*(x*(fp*r+f*rp)+2*(f*r))-s*x*(f*r)
      = x*(x-t)*fp*r := by
  rw [hf]
  grind only

/-- The scaled sixth affine and quadratic head multipliers cannot
have a common root without the exceptional square (3*l−5)^2. -/
theorem sixthSquare (l x : K)
    (h1 : 5*(l+5)*x-2*(l+15)=0)
    (h2 : -25*(l+5)*x^2+5*l*(l+5)*x-2*l^2-35*(l-5)=0) :
    (3*l-5)^2=0 := by
  calc
    _ = (l+5)*(-25*(l+5)*x^2+5*l*(l+5)*x-2*l^2-35*(l-5))
            +(3*l-5)^2 := by rw [h2]; grind only
    _ = -(5*(l+5)*x-2*(l+15)) *
          (-l^2+5*l*x-3*l+25*x+30) := by grind only
    _ = _ := by rw [h1]; grind only

end RKResearch.DIRK14.M5.SilentActiveSeventh

#print axioms RKResearch.DIRK14.M5.SilentActiveSeventh.derivativeAtRoot
#print axioms RKResearch.DIRK14.M5.SilentActiveSeventh.sixthSquare
