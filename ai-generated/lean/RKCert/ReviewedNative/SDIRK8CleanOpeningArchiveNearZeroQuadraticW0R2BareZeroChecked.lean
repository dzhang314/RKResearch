module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R2BareZeroData

@[expose] public section

/-! One closed bare r2 comparison in radical limb 0, with
29 retained and 28 high slots. No scaled target is compared. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open IntegerPolyRootReplay (eval)

theorem quadratic_w0_r2_bare_zero_literal_lengths :
    quadraticW0R2BareZeroRemainder.length=29 ∧ quadraticW0R2BareZeroCarry.length=28 :=
  ⟨rfl,rfl⟩

theorem quadratic_w0_r2_bare_zero_checked :
    quadraticW0R2BareTailLimbCheck 0 quadraticW0R2BareZeroBase quadraticW0R2BareZeroRemainder
      quadraticW0R2BareZeroCarry=true := by
  decide

theorem quadratic_w0_r2_bare_zero_remainder_read {R : Type*} [CommRing R] (t : R) (nil : t^29=0) :
    IntegerPolyRootReplay.Packing.read t (quadraticW0R2BareLimbExpr 0)=
      eval quadraticW0R2BareZeroRemainder t :=
  quadratic_w0_r2_bare_tail_limb_read t 0 quadraticW0R2BareZeroBase quadraticW0R2BareZeroRemainder
    quadraticW0R2BareZeroCarry nil quadratic_w0_r2_bare_zero_checked

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
