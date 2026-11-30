module

/-! Cleared normalized charge and two-test identities. -/@[expose] public section
namespace RKResearch.ERK11QuadraticEarlySupport
open Lean.Grind

theorem normalizeLiteralCharge {R : Type} [CommRing R] (b h w v : R) :
    (b*v*w)*h-(b*h*w)*v=0 := by grind

theorem twoTestCombination {R : Type} [CommRing R] (m n a b c d : R) :
    d*(m*a-n*b)-b*(m*c-n*d)=m*(a*d-c*b) := by grind

theorem affineDeterminant {R : Type} [CommRing R]
    (m0 m1 n0 n1 a b c d : R) :
    (m1*a-n1*b)*(-m0*c+n0*d)-(-m0*a+n0*b)*(m1*c-n1*d) =
      (m1*n0-m0*n1)*(a*d-c*b) := by grind

end RKResearch.ERK11QuadraticEarlySupport
#print axioms RKResearch.ERK11QuadraticEarlySupport.normalizeLiteralCharge
#print axioms RKResearch.ERK11QuadraticEarlySupport.twoTestCombination
#print axioms RKResearch.ERK11QuadraticEarlySupport.affineDeterminant
