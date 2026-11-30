module

public import Init

@[expose] public section

namespace RKResearch.DIRK14.InvisibleEarlyRoot

open Lean.Grind
variable {K : Type} [CommRing K]

theorem repairWeights (g a u : K) :
    g*(a-u)+g*u=g*a ∧
    g*(a-u)*0+(g*u)*a=(g*a)*u ∧
    (g*u)*a^2-(g*a)*u^2=a*(g*u*(a-u)) := by
  constructor
  · grind only
  constructor
  · grind only
  · grind only

theorem primitiveAtPivot (a : K) :
    2*a^3-3*a*a^2 = -(a^3) := by grind only

theorem rootDescent (a t1 t2 t3 t4 t5 : K)
    (h1 : t1=0)
    (h2 : t2=a*t1) (h3 : t3=a*t2) (h4 : t4=a*t3) (h5 : t5=a*t4) :
    t2=0 ∧ t3=0 ∧ t4=0 ∧ t5=0 := by grind only

end RKResearch.DIRK14.InvisibleEarlyRoot

#print axioms RKResearch.DIRK14.InvisibleEarlyRoot.repairWeights
#print axioms RKResearch.DIRK14.InvisibleEarlyRoot.rootDescent
