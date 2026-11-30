module

public import Init

@[expose] public section

namespace RKResearch.DIRK14.M4EulerShadow

open Lean.Grind

variable {R : Type} [CommRing R]

theorem fullPrimitiveHit (b c x f g ec e sc : R)
    (operatorEq : (c-x)*f=(1+b)*g) (literal : f=ec+b*(c-x)*sc)
    (terminal : c*ec=e) (eId : e=ec) :
    (1+b)*g=(1-x)*ec+b*(c-x)^2*sc := by
  have h := congrArg (fun z : R => (c-x)*z) literal
  grind only

theorem clearedColumnTap (b x c f k d tap : R)
    (first : d*f+tap*k=b*(c-x)*f)
    (second : (1+b)*d*f=b*(c-x)*f) :
    (1+b)*tap*k=b^2*(c-x)*f := by
  have h := congrArg (fun v : R => (1+b)*v) first
  grind only

theorem resonanceCancellation (a b f0 f1 rho : R)
    (anch0 : f0+rho*a=0) (anch1 : f1+rho*b=0) :
    b*f0-a*f1=0 := by
  have h₀ := congrArg (fun v : R => b*v) anch0
  have h₁ := congrArg (fun v : R => a*v) anch1
  grind only

theorem countedBlock :
    9 - 4 = (5 : Nat) ∧ 5 - (9 - 4) = (0 : Nat) ∧ 5 < (9 - 3 : Nat) := by
  decide

end RKResearch.DIRK14.M4EulerShadow

#print axioms RKResearch.DIRK14.M4EulerShadow.fullPrimitiveHit
#print axioms RKResearch.DIRK14.M4EulerShadow.clearedColumnTap
#print axioms RKResearch.DIRK14.M4EulerShadow.resonanceCancellation
