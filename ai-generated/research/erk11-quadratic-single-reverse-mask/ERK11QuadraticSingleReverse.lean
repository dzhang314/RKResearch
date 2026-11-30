module

/-! Scalar cores of the one-mask reverse-iterate comparison. -/@[expose] public section
namespace RKResearch.ERK11QuadraticSingleReverse
open Lean.Grind

theorem twoTraceColumns {R : Type} [CommRing R] (a b x y : R) :
    (a*x)*(b*y)-(a*y)*(b*x)=0 := by grind

theorem symmetricFromColumnCross {R : Type} [CommRing R] (u v m n0 n1 : R) :
    ((u-v)*m+n0)*n1-((u-v)*u*m+n1)*n0 =
        (u-v)*m*(n1-u*n0) := by grind

theorem sharedEdgeCross {R : Type} [CommRing R] (g h e a b : R)
    (ha : a=e*h) (hb : b=e*g) :
    g*a-h*b=0 := by rw [ha,hb]; grind

theorem positiveProjectionFactor {R : Type} [CommRing R] (r : R) :
    3*(3*r^2-8*r+6)=(3*r-4)^2+2 := by grind

end RKResearch.ERK11QuadraticSingleReverse
#print axioms RKResearch.ERK11QuadraticSingleReverse.twoTraceColumns
#print axioms RKResearch.ERK11QuadraticSingleReverse.symmetricFromColumnCross
#print axioms RKResearch.ERK11QuadraticSingleReverse.sharedEdgeCross
#print axioms RKResearch.ERK11QuadraticSingleReverse.positiveProjectionFactor
