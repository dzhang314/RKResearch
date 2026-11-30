module

public import Init

@[expose] public section

namespace RKResearch.DIRK14.M5EarlyHeads

open Lean.Grind

variable {R : Type} [CommRing R]

theorem shadowRescale (r s x v₁ v₂ b : R)
    (interp : (s-r)*b=(s-x)*v₁+(x-r)*v₂) :
    (x-r)*((s-r)*b-(s-r)*v₁) = (x-r)*(x-r)*(v₂-v₁) := by
  have h := congrArg (fun y : R => (x-r)*y) interp
  grind only

theorem scalarPairMultiply (f r p h b g : R)
    (actual : f=r*p) (leg : h=r*g) :
    f*b*g=p*b*h := by
  have h₁ := congrArg (fun z : R => z*b*g) actual
  have h₂ := congrArg (fun z : R => p*b*z) leg
  grind only

theorem capBudget :
    (3:Nat)+3=6 ∧ 6<7 ∧ 3+2=5 ∧ 8+5=13 ∧ 9+4=13 := by decide

end RKResearch.DIRK14.M5EarlyHeads

#print axioms RKResearch.DIRK14.M5EarlyHeads.shadowRescale
#print axioms RKResearch.DIRK14.M5EarlyHeads.scalarPairMultiply
