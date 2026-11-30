module

public import Init

@[expose] public section

namespace RKResearch.DIRK14.M5.InvariantIdentity

open Lean.Grind

variable {K : Type} [CommRing K]

theorem twoCutValue (omega A B T beta s deriv eta : K)
    (hT : T=omega*A) (hB : eta*B= -(beta*s*deriv*omega)) :
    eta*A*B= -(beta*s*deriv*T) := by
  rw [hT]
  have aux := congrArg (fun z : K => A*z) hB
  grind only

theorem quarticRemainder (x u v f0 f1 f2 f3 f4 : K)
    (root : x*x= -(u*x+v)) :
    f0+f1*x+f2*x^2+f3*x^3+f4*x^4
      = (f0-f2*v+f3*u*v+f4*(v^2-u^2*v))
        + x*(f1-f2*u+f3*(u^2-v)+f4*(-u^3+2*u*v)) := by
  have t3 := congrArg (fun z : K => x*z) root
  have t4 := congrArg (fun z : K => (x*x)*z) root
  have t3' : x^3=(u^2-v)*x+u*v := by grind only
  have t4' : x^4=(-u^3+2*u*v)*x+(v^2-u^2*v) := by grind only
  grind only

end RKResearch.DIRK14.M5.InvariantIdentity

#print axioms RKResearch.DIRK14.M5.InvariantIdentity.twoCutValue
#print axioms RKResearch.DIRK14.M5.InvariantIdentity.quarticRemainder
