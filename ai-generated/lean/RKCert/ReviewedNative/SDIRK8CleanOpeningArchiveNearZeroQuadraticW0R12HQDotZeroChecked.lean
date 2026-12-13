module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R12HQDotZeroData

@[expose] public section

/-! One closed stripped H dot Q comparison, radical limb 0.
The padded split is exactly 31 retained and 30 high. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open IntegerPolyRootReplay (eval)

theorem quadratic_w0_r12_hq_dot_zero_literal_lengths :
    quadraticW0R12HQDotZeroRemainder.length=31 ∧ quadraticW0R12HQDotZeroCarry.length=30 :=
  ⟨rfl,rfl⟩

theorem quadratic_w0_r12_hq_dot_zero_checked :
    quadraticW0R12HQDotLimbCheck 0 quadraticW0R12HQDotZeroBase quadraticW0R12HQDotZeroRemainder quadraticW0R12HQDotZeroCarry=true := by
  decide

theorem quadratic_w0_r12_hq_dot_zero_remainder_read {R : Type*} [CommRing R] (t : R)
    (nil : t^31=0) :
    IntegerPolyRootReplay.Packing.read t
      (quadraticR0DotExpr quadraticW0R12HQLeft quadraticW0R12HQRight 0)=
      eval quadraticW0R12HQDotZeroRemainder t :=
  quadratic_w0_r12_hq_dot_limb_read t 0 quadraticW0R12HQDotZeroBase quadraticW0R12HQDotZeroRemainder
    quadraticW0R12HQDotZeroCarry nil quadratic_w0_r12_hq_dot_zero_checked

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
