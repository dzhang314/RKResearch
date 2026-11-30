module

/-! Scalar identities for the two literal reverse-mask placements. -/@[expose] public section
namespace RKResearch.ERK11QuadraticDoubleReverse
open Lean.Grind

theorem twoChargePivot {R : Type} [CommRing R] (a b s u : R) :
    (a+b)*(a*s^2+b*u^2)-(a*s+b*u)^2 = a*b*(s-u)^2 := by grind

theorem twoChargeSum {R : Type} [CommRing R] (a b s u : R) :
    (a+b)*(a*s^3+b*u^3)-(a*s+b*u)*(a*s^2+b*u^2) =
      (s+u)*a*b*(s-u)^2 := by grind

theorem twoChargeProduct {R : Type} [CommRing R] (a b s u : R) :
    (a*s+b*u)*(a*s^3+b*u^3)-(a*s^2+b*u^2)^2 =
      (s*u)*a*b*(s-u)^2 := by grind

theorem symmetricReverseRead {R : Type} [CommRing R] (s u n0 n1 n2 : R)
    (h : n2-s*n1=u*(n1-s*n0)) :
    n2-(s+u)*n1+(s*u)*n0=0 := by
  calc
    n2-(s+u)*n1+(s*u)*n0 = (n2-s*n1)-u*(n1-s*n0) := by grind
    _ = 0 := by rw [h]; grind

theorem threeMinorRelation {R : Type} [CommRing R] (m0 m1 m2 m3 : R) :
    m0*(m1*m3-m2^2) =
      m1*(m0*m3-m1*m2)-m2*(m0*m2-m1^2) := by grind

theorem clearedRootNorm {R : Type} [CommRing R] (D S T a b s : R)
    (hs : D*s^2-S*s+T=0) (ha : a+b*s=0) :
    D*a^2+S*a*b+T*b^2=0 := by
  have h : a = -(b*s) := by grind
  rw [h]
  calc
    D*(-(b*s))^2+S*(-(b*s))*b+T*b^2 = b^2*(D*s^2-S*s+T) := by grind
    _ = 0 := by rw [hs]; grind

end RKResearch.ERK11QuadraticDoubleReverse
#print axioms RKResearch.ERK11QuadraticDoubleReverse.twoChargePivot
#print axioms RKResearch.ERK11QuadraticDoubleReverse.twoChargeSum
#print axioms RKResearch.ERK11QuadraticDoubleReverse.twoChargeProduct
#print axioms RKResearch.ERK11QuadraticDoubleReverse.symmetricReverseRead
#print axioms RKResearch.ERK11QuadraticDoubleReverse.threeMinorRelation
#print axioms RKResearch.ERK11QuadraticDoubleReverse.clearedRootNorm
