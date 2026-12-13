module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R12HQDotOneData

@[expose] public section

/-! One closed stripped H dot Q comparison, radical limb one.
The padded split is exactly 31 retained and 30 high. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open IntegerPolyRootReplay (eval)

theorem quadratic_w0_r12_hq_dot_one_literal_lengths :
    quadraticW0R12HQDotOneRemainder.length=31 ∧ quadraticW0R12HQDotOneCarry.length=30 :=
  ⟨rfl,rfl⟩

theorem quadratic_w0_r12_hq_dot_one_checked :
    quadraticW0R12HQDotOneCheck quadraticW0R12HQDotOneBase quadraticW0R12HQDotOneRemainder quadraticW0R12HQDotOneCarry=true := by
  decide

theorem quadratic_w0_r12_hq_dot_one_remainder_read {R : Type*} [CommRing R] (t : R)
    (nil : t^31=0) :
    IntegerPolyRootReplay.Packing.read t
      (quadraticR0DotExpr quadraticW0R12HQLeft quadraticW0R12HQRight 1)=
      eval quadraticW0R12HQDotOneRemainder t :=
  quadratic_w0_r12_hq_dot_one_read t quadraticW0R12HQDotOneBase quadraticW0R12HQDotOneRemainder
    quadraticW0R12HQDotOneCarry nil quadratic_w0_r12_hq_dot_one_checked

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
