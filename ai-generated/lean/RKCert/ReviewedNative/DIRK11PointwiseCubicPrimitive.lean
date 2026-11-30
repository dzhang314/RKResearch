module

/-! Cleared primitive identities for the normalized pointwise DIRK11 cut. -/@[expose] public section
namespace RKResearch.DIRK11PointwiseCubicPrimitive
open Lean.Grind
variable {R : Type} [CommRing R]

def primitive12 (x t y : R) : R :=
  3*y^4-4*(x+t)*y^3+6*x*t*y^2

def weightedPrimitive60 (x t y : R) : R :=
  12*y^5-15*(x+t)*y^4+20*x*t*y^3

theorem endpoint (x t : R) :
    primitive12 x t x = x^3*(2*t-x) := by
  unfold primitive12
  grind

theorem weightedEndpoint (x t : R) :
    weightedPrimitive60 x t x = x^4*(5*t-3*x) := by
  unfold weightedPrimitive60
  grind

theorem centeredSquare (x t y : R) (hm : x=2*t) :
    primitive12 x t y = 3*y^2*(y-x)^2 := by
  subst x
  unfold primitive12
  grind

theorem centeredWeighted (x t : R) (hm : x=2*t) :
    2*weightedPrimitive60 x t x = -x^5 := by
  subst x
  unfold weightedPrimitive60
  grind

end RKResearch.DIRK11PointwiseCubicPrimitive
#print axioms RKResearch.DIRK11PointwiseCubicPrimitive.endpoint
#print axioms RKResearch.DIRK11PointwiseCubicPrimitive.weightedEndpoint
#print axioms RKResearch.DIRK11PointwiseCubicPrimitive.centeredSquare
#print axioms RKResearch.DIRK11PointwiseCubicPrimitive.centeredWeighted
