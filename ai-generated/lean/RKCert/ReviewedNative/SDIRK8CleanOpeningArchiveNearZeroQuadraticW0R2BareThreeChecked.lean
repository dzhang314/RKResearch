module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R2BareThreeData

@[expose] public section

/-! One closed bare r2 comparison in radical limb 3, with
29 retained and 28 high slots. No scaled target is compared. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open IntegerPolyRootReplay (eval)

theorem quadratic_w0_r2_bare_three_literal_lengths :
    quadraticW0R2BareThreeRemainder.length=29 ∧ quadraticW0R2BareThreeCarry.length=28 :=
  ⟨rfl,rfl⟩

theorem quadratic_w0_r2_bare_three_checked :
    quadraticW0R2BareTailLimbCheck 3 quadraticW0R2BareThreeBase quadraticW0R2BareThreeRemainder
      quadraticW0R2BareThreeCarry=true := by
  decide

theorem quadratic_w0_r2_bare_three_remainder_read {R : Type*} [CommRing R] (t : R) (nil : t^29=0) :
    IntegerPolyRootReplay.Packing.read t (quadraticW0R2BareLimbExpr 3)=
      eval quadraticW0R2BareThreeRemainder t :=
  quadratic_w0_r2_bare_tail_limb_read t 3 quadraticW0R2BareThreeBase quadraticW0R2BareThreeRemainder
    quadraticW0R2BareThreeCarry nil quadratic_w0_r2_bare_three_checked

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
