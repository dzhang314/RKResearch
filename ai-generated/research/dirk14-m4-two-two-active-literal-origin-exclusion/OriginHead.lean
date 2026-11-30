module

public import Init

@[expose] public section

namespace RKResearch.DIRK14.M4OriginHead

open Lean.Grind

variable {R : Type} [CommRing R]

theorem pureOriginHeadEvaluation (zero val w a : R)
    (unit : w=1) (clock : zero=0) (scalar : val=0) :
    val+w*(zero-a) = -a := by grind only

theorem anchoredHeadMatching (p0 x a : R) :
    (-(x-a))* (x*p0) + (x-a)*(x*p0)=0 := by grind only

end RKResearch.DIRK14.M4OriginHead

#print axioms RKResearch.DIRK14.M4OriginHead.pureOriginHeadEvaluation
#print axioms RKResearch.DIRK14.M4OriginHead.anchoredHeadMatching
