module

public import Init

@[expose] public section

namespace RKResearch.DIRK14.M4
open Lean.Grind
variable {K : Type} [CommRing K]

def prim1Num (u x : K) := x^2*(x-u)^2*(2*x-u)
def prim2Num (u x : K) := x^3*(x-u)^2*(5*x-2*u)

/-- Integer-cleared determinant of the last two genuine physical reads. -/
theorem fourthPivotDet (u x : K) :
    prim1Num u x * ((x-u)*(5*x-u)) - prim2Num u x * (x-u) =
      x^2*(x-u)^3*(5*x^2-5*u*x+u^2) := by
  unfold prim1Num prim2Num
  grind only

theorem lastQuadFactor (a b u x : K) (hs : a+b=u) (hp : 5*a*b=u^2) :
    5*x^2-5*u*x+u^2 = 5*(x-a)*(x-b) := by
  rw [← hp, ← hs]
  grind only

end RKResearch.DIRK14.M4
#print axioms RKResearch.DIRK14.M4.fourthPivotDet
#print axioms RKResearch.DIRK14.M4.lastQuadFactor
