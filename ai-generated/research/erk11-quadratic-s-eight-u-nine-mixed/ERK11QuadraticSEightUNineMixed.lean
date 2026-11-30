module

/-! Scalar products for the disjoint-support forward/adjoint comparison. -/@[expose] public section
namespace RKResearch.ERK11QuadraticSEightUNineMixed
open Lean.Grind

theorem sharedCoordinateCross {R : Type} [CommRing R] (b f g a c q d : R) :
    (b*q^2*a*c)*(b*f*g) = (b*f*q*a)*(b*g*q*c) := by grind

theorem dividedQuadraticNorm {R : Type} [CommRing R] (a b s p q : R)
    (hs : s^2-p*s+q=0) (ha : a+b*s=0) :
    a^2+p*a*b+q*b^2=0 := by
  have h : a=-(b*s) := by grind
  rw [h]
  calc
    (-(b*s))^2+p*(-(b*s))*b+q*b^2 = b^2*(s^2-p*s+q) := by grind
    _ = 0 := by rw [hs]; grind

theorem pairOfAffineTerms {R : Type} [CommRing R] (a b c d s : R)
    (h1 : a+b*s=0) (h2 : c+d*s=0) : a*d-b*c=0 := by
  calc
    a*d-b*c = (a+b*s)*d-b*(c+d*s) := by grind
    _ = 0 := by rw [h1,h2]; grind

end RKResearch.ERK11QuadraticSEightUNineMixed
#print axioms RKResearch.ERK11QuadraticSEightUNineMixed.sharedCoordinateCross
#print axioms RKResearch.ERK11QuadraticSEightUNineMixed.dividedQuadraticNorm
#print axioms RKResearch.ERK11QuadraticSEightUNineMixed.pairOfAffineTerms
