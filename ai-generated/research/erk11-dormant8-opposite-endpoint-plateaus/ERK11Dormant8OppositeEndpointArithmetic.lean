module

/-! Single-residual-row clearing for an opposite-endpoint plateau. -/@[expose] public section
namespace RKResearch.ERK11Dormant8OppositeEndpointArithmetic
open Lean.Grind

theorem doubledRootMask {R : Type} [CommRing R]
    (x s ρ b ω Q M : R) (hr : ρ=b*ω)
    (hm : (s-x)*M = -(b*ω*Q)) :
    (x-s)*M=ρ*Q := by
  calc
    _ = -((s-x)*M) := by grind
    _ = _ := by rw [hm,hr]; grind

theorem leftCornerProjectivity :
    ((16*3+3*(10+3) : Int) % 19) = 11 := by decide

theorem rightCornerProjectivity :
    ((16*15+11*(12+15) : Int) % 17) = 10 := by decide

end RKResearch.ERK11Dormant8OppositeEndpointArithmetic
#print axioms RKResearch.ERK11Dormant8OppositeEndpointArithmetic.doubledRootMask
#print axioms RKResearch.ERK11Dormant8OppositeEndpointArithmetic.leftCornerProjectivity
#print axioms RKResearch.ERK11Dormant8OppositeEndpointArithmetic.rightCornerProjectivity
