module

public import Init

@[expose] public section

namespace RKResearch.DIRK14.M5GridEscapeEarlyTheta

open Lean.Grind

variable {R : Type} [CommRing R]

theorem fullLocalRepair (W z p L La : R) :
    W*(z-p*L)+W*(L-La)*p=W*(z-p*La) := by
  grind only

theorem thirdQuadraticRepair (W z p y a b sigma eta : R) :
    W*(z-p*(sigma*y+eta*y*y))+eta*W*(y-a)*(y-b)*p =
      W*(z+eta*a*b*p-(sigma+eta*(a+b))*y*p) := by
  grind only

theorem vanishBeforeThird (W y a b s x : R)
    (h : W=0 ∨ y=a ∨ y=b) :
    s*W*(y-a)*(y-b)*x=0 := by
  grind only

theorem noRepairReadAtClock (W y theta k : R) (h : y=theta) :
    k*(y-theta)*W=0 := by
  grind only

theorem newFirstThreeBudget :
    (3:Nat)+1=4 ∧ 4+1=5 ∧ 720*2=1440 ∧ 720*4=2880 ∧ 4+4=8 := by decide

end RKResearch.DIRK14.M5GridEscapeEarlyTheta

#print axioms RKResearch.DIRK14.M5GridEscapeEarlyTheta.fullLocalRepair
#print axioms RKResearch.DIRK14.M5GridEscapeEarlyTheta.thirdQuadraticRepair
#print axioms RKResearch.DIRK14.M5GridEscapeEarlyTheta.vanishBeforeThird
