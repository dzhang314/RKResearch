module

public import Init

@[expose] public section
namespace RKResearch.DIRK14.M4.FiveNested
open Lean.Grind
variable {K : Type} [CommRing K]
def bracket (j k t z S : K) := ((j+2)*k-1)*t-(j+3-S)*k*z
theorem slope (j k t z S : K) :
    bracket (j+1) k t z S-bracket j k t z S=k*(t-z) := by
  unfold bracket
  grind only
theorem contact (j k t z : K)
    (h₁ : ((j+2)*k-1)*t=(j+3)*k*z)
    (h₂ : ((j+3)*k-1)*t=(j+4)*k*z) : k*(t-z)=0 := by grind only
theorem contactScale (j k t : K) (h : ((j+2)*k-1)*t=(j+3)*k*t) :
    (k+1)*t=0 := by grind only
end RKResearch.DIRK14.M4.FiveNested
#print axioms RKResearch.DIRK14.M4.FiveNested.slope
#print axioms RKResearch.DIRK14.M4.FiveNested.contact
#print axioms RKResearch.DIRK14.M4.FiveNested.contactScale
