module

public import Init

@[expose] public section
namespace RKResearch.DIRK14.M4.FiveDebut
open Lean.Grind
variable {K : Type} [CommRing K]
theorem rankOneUpdate (x y r s : K) :
    (r+s)*(r*x^2+s*y^2)-(r*x+s*y)^2=r*s*(x-y)^2 := by grind only
theorem finalNumerator (x : K) :
    (-1) * ((18*x-2)*(x-1))-(-36*x+20)*(x-1)=18*(x-1)^2 := by grind only
end RKResearch.DIRK14.M4.FiveDebut
#print axioms RKResearch.DIRK14.M4.FiveDebut.rankOneUpdate
#print axioms RKResearch.DIRK14.M4.FiveDebut.finalNumerator
