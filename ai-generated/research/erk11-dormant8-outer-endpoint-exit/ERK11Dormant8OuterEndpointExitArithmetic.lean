module

/-! Clear the two-clock mixed relation before either active outer endpoint is imposed. -/@[expose] public section
namespace RKResearch.ERK11Dormant8OuterEndpointExitArithmetic
open Lean.Grind

theorem clearOuterClock {R : Type} [CommRing R]
    (H C I₀ I₁ I₂ s z : R)
    (hs : H*s=C) (h : I₂-(s+z)*I₁+s*z*I₀=0) :
    z*(H*I₁-C*I₀)=H*I₂-C*I₁ := by
  have hI : I₂=(s+z)*I₁-s*z*I₀ := by grind
  rw [← hs,hI]
  grind

theorem leftOuterResidues :
    ((5 : Int) % 23) ≠ 0 ∧ ((22 : Int) % 23) ≠ 0 := by decide

theorem rightOuterResidue : ((20 : Int) % 31) ≠ 0 := by decide

end RKResearch.ERK11Dormant8OuterEndpointExitArithmetic
#print axioms RKResearch.ERK11Dormant8OuterEndpointExitArithmetic.clearOuterClock
#print axioms RKResearch.ERK11Dormant8OuterEndpointExitArithmetic.leftOuterResidues
#print axioms RKResearch.ERK11Dormant8OuterEndpointExitArithmetic.rightOuterResidue
