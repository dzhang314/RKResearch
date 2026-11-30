module

public import Init

@[expose] public section

namespace RKResearch.ERK12TwoRawReverse

open Lean
set_option maxHeartbeats 0

def det {R : Type u} [Grind.CommRing R]
    (a b c d e f g h i : R) : R :=
  a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)

theorem firstOrderingEliminate {R : Type u} [Grind.CommRing R] (x y : R) :
    3*(3*x*y-3*x-4*y*y+5*y) -
      (3*y-3)*(3*x-2*y*y+y) = 3*y*(y-2)*(2*y-3) := by
  grind only

theorem secondOrderingEliminate {R : Type u} [Grind.CommRing R] (x y : R) :
    3*y*(3*x*y-3*x-5*y+4) -
      (3*y-3)*(3*x*y+y-2) = -3*(2*y-1)*(3*y-2) := by
  grind only

theorem firstAugmented {R : Type u} [Grind.CommRing R] (x y v : R) :
    let h := 3-2*y
    det 4 (6*y*(y-1)) (x*x*(3-2*x)*v)
      (4*(h-(y-1)*(x-1))) (4*h*y*(y*y-1)) (h*x*x*(2-x*x)*v)
      (-4*h-8*(x-1)) (2*h*(y+y*y*(2*y-3))) (-h*x*x*v) =
      48*h*v*x*x*y*(x-1)*(x-y)^2*(y-1) := by
  unfold det
  grind only

theorem secondAugmented {R : Type u} [Grind.CommRing R] (x y v : R) :
    let h := 3*y-2
    det (12-8*y) (6*y*(y-1)) (x*x*(3-2*x)*v)
      (-4*(h*(y*y-2)-y*(y-1)*(x-y))) (4*h*y*(y*y-1)) (h*x*x*(2-x*x)*v)
      (-4*h*h-8*y*y*(x-y)) (2*y*h*(h-y*y)) (-h*h*x*x*v) =
      48*h*v*x*x*y^3*(x-1)^2*(x-y)*(y-1) := by
  unfold det
  grind only

theorem thirdAtHClock {R : Type u} [Grind.CommRing R] (y z v d : R) :
    let h := 3*y-2*z
    det (4*y) (6*z*(z-y)) ((3*y-2)*v+(6*y-4)*d)
      (4*(h*y*y+y*(y-z)*(1-y))) (4*h*z*(z*z-y*y))
      (h*((2*y*y-1)*v+(4*y*y-2)*d))
      (-4*y*y*h-8*y*y*(1-y)) (2*h*(z*z*(2*z-3*y)+y*y*z))
      (-y*y*h*(v+2*d)) =
      48*h*y*y*z*(v+2*d)*(y-1)*(y-z)*(z-1)^2 := by
  unfold det
  grind only

end RKResearch.ERK12TwoRawReverse

#print axioms RKResearch.ERK12TwoRawReverse.firstOrderingEliminate
#print axioms RKResearch.ERK12TwoRawReverse.secondOrderingEliminate
#print axioms RKResearch.ERK12TwoRawReverse.firstAugmented
#print axioms RKResearch.ERK12TwoRawReverse.secondAugmented
#print axioms RKResearch.ERK12TwoRawReverse.thirdAtHClock
