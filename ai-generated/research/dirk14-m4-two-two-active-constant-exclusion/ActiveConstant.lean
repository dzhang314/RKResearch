module

public import Init

@[expose] public section

namespace RKResearch.DIRK14.M4ActiveConstant

open Lean.Grind

variable {R : Type} [CommRing R]

theorem loweredTerminalGrade (x z p h t b0 b1 b2 rho : R)
    (terminal : h=t*z+(b0+b1*x+b2*x*x)*p)
    (unit : rho*b2=1) :
    x*x*p-rho*h= -rho*(t*z+(b0+b1*x)*p) := by
  have hs := congrArg (fun v : R => rho*v) terminal
  have hu := congrArg (fun v : R => v*x*x*p) unit
  grind only

theorem terminalPolynomialComparison (g s p l k t : R)
    (full : g+s*p=t*k) :
    l*g+l*s*p=t*l*k := by
  have h := congrArg (fun v : R => v*l) full
  grind only

theorem degreeChecks : (6:Nat)=4+2 ∧ 7=5+2 ∧ 5>4 := by decide

end RKResearch.DIRK14.M4ActiveConstant

#print axioms RKResearch.DIRK14.M4ActiveConstant.loweredTerminalGrade
