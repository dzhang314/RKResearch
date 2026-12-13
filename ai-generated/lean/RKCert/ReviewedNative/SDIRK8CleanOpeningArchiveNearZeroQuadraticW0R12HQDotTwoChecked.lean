module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R12HQDotTwoData

@[expose] public section

/-! One closed stripped H dot Q comparison, radical limb 2.
The padded split is exactly 31 retained and 30 high. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open IntegerPolyRootReplay (eval)

theorem quadratic_w0_r12_hq_dot_two_literal_lengths :
    quadraticW0R12HQDotTwoRemainder.length=31 ∧ quadraticW0R12HQDotTwoCarry.length=30 :=
  ⟨rfl,rfl⟩

theorem quadratic_w0_r12_hq_dot_two_checked :
    quadraticW0R12HQDotLimbCheck 2 quadraticW0R12HQDotTwoBase quadraticW0R12HQDotTwoRemainder quadraticW0R12HQDotTwoCarry=true := by
  decide

theorem quadratic_w0_r12_hq_dot_two_remainder_read {R : Type*} [CommRing R] (t : R)
    (nil : t^31=0) :
    IntegerPolyRootReplay.Packing.read t
      (quadraticR0DotExpr quadraticW0R12HQLeft quadraticW0R12HQRight 2)=
      eval quadraticW0R12HQDotTwoRemainder t :=
  quadratic_w0_r12_hq_dot_limb_read t 2 quadraticW0R12HQDotTwoBase quadraticW0R12HQDotTwoRemainder
    quadraticW0R12HQDotTwoCarry nil quadratic_w0_r12_hq_dot_two_checked

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
