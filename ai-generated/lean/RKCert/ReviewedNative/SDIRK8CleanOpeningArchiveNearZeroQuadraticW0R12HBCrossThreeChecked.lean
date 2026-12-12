module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R12HBCrossThreeData

@[expose] public section

/-! Only H.b radical limb 3, with the exact padded 32+28
split and a conditional read using the shared H.b checker. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open IntegerPolyRootReplay (eval)

theorem quadratic_w0_r12_h_b_three_literal_lengths :
    quadraticW0R12HBThreeRemainder.length=32 ∧ quadraticW0R12HBThreeCarry.length=28 :=
  ⟨rfl,rfl⟩

theorem quadratic_w0_r12_h_b_three_checked :
    quadraticW0R12HBLimbCheck 3 quadraticW0R12HBThreeBase quadraticW0R12HBThreeRemainder
      quadraticW0R12HBThreeCarry=true := by
  decide

theorem quadratic_w0_r12_h_b_three_remainder_read {R : Type*} [CommRing R] (t : R)
    (nil : t^32=0) :
    IntegerPolyRootReplay.Packing.read t (quadraticW0R12HBExpr 3)=
      eval quadraticW0R12HBThreeRemainder t :=
  quadratic_w0_r12_h_b_limb_read t 3 quadraticW0R12HBThreeBase quadraticW0R12HBThreeRemainder
    quadraticW0R12HBThreeCarry nil quadratic_w0_r12_h_b_three_checked

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
