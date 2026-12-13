module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R2BareOne
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R2BareOneData

@[expose] public section

/-! One closed bare r2 comparison in radical limb 1, with
29 retained and 28 high slots. No scaled target is compared. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open IntegerPolyRootReplay (eval)

theorem quadratic_w0_r2_bare_one_literal_lengths :
    quadraticW0R2BareOneRemainder.length=29 ∧ quadraticW0R2BareOneCarry.length=28 :=
  ⟨rfl,rfl⟩

theorem quadratic_w0_r2_bare_one_checked :
    quadraticW0R2BareOneLimbCheck quadraticW0R2BareOneBase quadraticW0R2BareOneRemainder
      quadraticW0R2BareOneCarry=true := by
  decide

theorem quadratic_w0_r2_bare_one_remainder_read {R : Type*} [CommRing R] (t : R) (nil : t^29=0) :
    IntegerPolyRootReplay.Packing.read t quadraticW0R2BareOneExpr=
      eval quadraticW0R2BareOneRemainder t :=
  quadratic_w0_r2_bare_one_carry_read t quadraticW0R2BareOneBase quadraticW0R2BareOneRemainder
    quadraticW0R2BareOneCarry nil quadratic_w0_r2_bare_one_checked

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
