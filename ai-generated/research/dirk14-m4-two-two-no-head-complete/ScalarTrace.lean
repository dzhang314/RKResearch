module

public import Init

@[expose] public section

namespace RKResearch.DIRK14.M4ScalarTrace

open Lean.Grind

variable {R : Type} [CommRing R]

/-- The replacement coordinate uses only earlier registrations and its
    own pivot. It has an explicit cleared inverse at a unit pivot. -/
theorem lowerTriangularReplacement (a d tail t p p' : R)
    (h : t=tail+a*p) (unit : d*a=1) (back : p'=d*(t-tail)) :
    p'=p := by
  have hu := congrArg (fun z : R => z*p) unit
  have ht := congrArg (fun z : R => d*z) h
  grind only

/-- A linear trace read that kills the two local pure generators
    sees just a multiple of the normalized scalar coordinate. -/
theorem scalarTraceRead (m u v a b c : R) (hu : u=0) (hv : v=0) :
    a*m+b*u+c*v=a*m := by grind only

theorem paidIterationDegrees : (6:Nat)+1=7 ∧ 6+2=8 ∧ 7+1=8 ∧ 7+2=9 := by decide

end RKResearch.DIRK14.M4ScalarTrace

#print axioms RKResearch.DIRK14.M4ScalarTrace.lowerTriangularReplacement
#print axioms RKResearch.DIRK14.M4ScalarTrace.scalarTraceRead
