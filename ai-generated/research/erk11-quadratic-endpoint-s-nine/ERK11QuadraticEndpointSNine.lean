module

/-! Scalar gates for the forward mask in the row-nine/ten/eleven collision. -/@[expose] public section
namespace RKResearch.ERK11QuadraticEndpointSNine
open Lean.Grind

theorem forwardColumnCross {R : Type} [CommRing R] (u s m n0 n1 : R) :
    ((u-s)*m-n0)*n1-((u-s)*u*m-n1)*n0 =
      (u-s)*m*(n1-u*n0) := by grind

theorem outgoingPivotFree {R : Type} [CommRing R] (W m B a b s : R)
    (h : W*B-m*(b-s*a-B)=0) :
    W*B-m*(b-B)+s*m*a=0 := by
  calc
    W*B-m*(b-B)+s*m*a = W*B-m*(b-s*a-B) := by grind
    _ = 0 := h

theorem positiveProjectionFactor {R : Type} [CommRing R] (r : R) :
    3*(3*r^2-8*r+6)=(3*r-4)^2+2 := by grind

end RKResearch.ERK11QuadraticEndpointSNine
#print axioms RKResearch.ERK11QuadraticEndpointSNine.forwardColumnCross
#print axioms RKResearch.ERK11QuadraticEndpointSNine.outgoingPivotFree
#print axioms RKResearch.ERK11QuadraticEndpointSNine.positiveProjectionFactor
