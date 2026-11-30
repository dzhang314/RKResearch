module

public import Init

@[expose] public section

namespace RKResearch.DIRK14.M4OriginFactor

open Lean.Grind

variable {R : Type} [CommRing R]

theorem scalarCancellation (g s p x p0 om k : R)
    (shape : g+s*p=om*x*k) (factor : p=x*p0) :
    g=x*(om*k-s*p0) := by grind only

theorem anchorAndSelect (p0 x a tau : R) :
    (x-a)*(x*p0)=x*(x-a)*p0 ∧
    (x-tau)*(x*p0)=x*((x-tau)*p0) := by
  constructor <;> grind only

theorem paidOrders :
    (4:Nat)+1=5 ∧ 5+1=6 ∧ 4+2=6 := by decide

end RKResearch.DIRK14.M4OriginFactor

#print axioms RKResearch.DIRK14.M4OriginFactor.scalarCancellation
#print axioms RKResearch.DIRK14.M4OriginFactor.anchorAndSelect
