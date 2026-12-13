module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R12HQDotThreeData

@[expose] public section

/-! One closed stripped H dot Q comparison, radical limb 3.
The padded split is exactly 31 retained and 30 high. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open IntegerPolyRootReplay (eval)

theorem quadratic_w0_r12_hq_dot_three_literal_lengths :
    quadraticW0R12HQDotThreeRemainder.length=31 ∧ quadraticW0R12HQDotThreeCarry.length=30 :=
  ⟨rfl,rfl⟩

theorem quadratic_w0_r12_hq_dot_three_checked :
    quadraticW0R12HQDotLimbCheck 3 quadraticW0R12HQDotThreeBase quadraticW0R12HQDotThreeRemainder quadraticW0R12HQDotThreeCarry=true := by
  decide

theorem quadratic_w0_r12_hq_dot_three_remainder_read {R : Type*} [CommRing R] (t : R)
    (nil : t^31=0) :
    IntegerPolyRootReplay.Packing.read t
      (quadraticR0DotExpr quadraticW0R12HQLeft quadraticW0R12HQRight 3)=
      eval quadraticW0R12HQDotThreeRemainder t :=
  quadratic_w0_r12_hq_dot_limb_read t 3 quadraticW0R12HQDotThreeBase quadraticW0R12HQDotThreeRemainder
    quadraticW0R12HQDotThreeCarry nil quadratic_w0_r12_hq_dot_three_checked

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
