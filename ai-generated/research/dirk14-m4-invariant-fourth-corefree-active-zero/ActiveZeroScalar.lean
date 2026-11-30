module

public import Init

@[expose] public section
namespace RKResearch.DIRK14.M4.ActiveZero
open Lean.Grind
variable {K : Type} [CommRing K]
def bracket (j k t T e : K) := ((j+2)*k-1)*t+(j+3-T)*e
theorem slope (j k t T e : K) :
    bracket (j+1) k t T e-bracket j k t T e=k*t+e := by
  unfold bracket
  grind only
theorem terminalCoefficient (j k t T : K) :
    bracket j k t T (-(k*t))=t*((T-1)*k-1) := by
  unfold bracket
  grind only
end RKResearch.DIRK14.M4.ActiveZero
#print axioms RKResearch.DIRK14.M4.ActiveZero.slope
#print axioms RKResearch.DIRK14.M4.ActiveZero.terminalCoefficient
