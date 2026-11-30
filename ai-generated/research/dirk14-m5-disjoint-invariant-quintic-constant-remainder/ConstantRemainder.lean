module

public import Init

@[expose] public section

namespace RKResearch.DIRK14.M5.ConstantRemainder

open Lean.Grind
variable {K : Type} [CommRing K]

theorem terminalGradeCancellation (t u p x v0 v1 v2 rho : K)
    (unit : rho*v2=1) :
    x*x*p-rho*(t*u+(v0+v1*x+v2*x*x)*p)
       = -(rho*(t*u+(v0+v1*x)*p)) := by
  have h := congrArg (fun z : K => z*x*x*p) unit
  grind only

theorem quadraticRemainderCleared
    (x a b c d e f l : K) (root : a*x*x+b*x+c=0) :
    a*a*(d*x^3+e*x*x+f*x+l)
      = (a*a*l-a*e*c+d*b*c)
        + x*(a*a*f-a*e*b+d*(b*b-a*c)) := by
  have q1 := congrArg (fun t : K => a*t) root
  have q2 := congrArg (fun t : K => (a*x-b)*t) root
  grind only

end RKResearch.DIRK14.M5.ConstantRemainder

#print axioms RKResearch.DIRK14.M5.ConstantRemainder.terminalGradeCancellation
#print axioms RKResearch.DIRK14.M5.ConstantRemainder.quadraticRemainderCleared
