module

public import Init

@[expose] public section
namespace RKResearch.DIRK14.M4.GaussianSixth
open Lean.Grind
variable {R : Type} [CommRing R]

theorem cross (x : R) :
    -(180*x^2-195*x+26)*(5*x-2)*(7*x-6)
      +7*(15*x-14)*x*(30*x^2-35*x+8) =
         -6*(15*x-13)*(35*x^3-60*x^2+30*x-4) := by
  grind only

theorem terminalCross (d s w u a x : R) (h : d=w*s) (v : u=x*w*a) :
    x*a*d-u*s=0 := by
  rw [h,v]
  grind only

end RKResearch.DIRK14.M4.GaussianSixth
#print axioms RKResearch.DIRK14.M4.GaussianSixth.cross
#print axioms RKResearch.DIRK14.M4.GaussianSixth.terminalCross

end
