module

public import Init

@[expose] public section

namespace RKResearch.DIRK14.JointQuartic

open Lean.Grind
variable {K : Type} [CommRing K]

theorem determinantCore (t : K) :
    9*(8*t^2-9*t+2)*(2*t-1)*(10*t^2-10*t+1)
      -(70*t^3-112*t^2+51*t-6)*(20*t^2-20*t+3)
       =4*t*(t-1)^2*(10*t^2-15*t+6) := by
  grind only

theorem positiveQuadratic (t : K) :
    8*(10*t^2-15*t+6)=5*(4*t-3)^2+3 := by grind only

end RKResearch.DIRK14.JointQuartic

#print axioms RKResearch.DIRK14.JointQuartic.determinantCore
#print axioms RKResearch.DIRK14.JointQuartic.positiveQuadratic
