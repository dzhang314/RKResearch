module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R12HCrossOneData

@[expose] public section

/-! One stock comparison of the (32+27)-slot H.a radical limb 1,
and its conditional read in any commutative ring. No other limb
or physical residual is asserted. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open IntegerPolyRootReplay (eval)

theorem quadratic_w0_r12_h_a_one_checked :
    quadraticW0R12HAOneLimbCheck quadraticW0R12HAOneBase quadraticW0R12HAOneRemainder
      quadraticW0R12HAOneCarry=true := by
  decide

theorem quadratic_w0_r12_h_a_one_remainder_read {R : Type*} [CommRing R] (t : R)
    (nil : t^32=0) :
    IntegerPolyRootReplay.Packing.read t (quadraticR0CrossExpr
      quadraticW0C0MassTape (quadraticTapePrefix 32 quadraticW0C3ClockRemainder)
      quadraticW0C0ClockTape (quadraticTapePrefix 32 quadraticW0C3MassRemainder) 1)=
      eval quadraticW0R12HAOneRemainder t :=
  quadratic_w0_r12_h_a_one_read t quadraticW0R12HAOneBase quadraticW0R12HAOneRemainder
    quadraticW0R12HAOneCarry nil quadratic_w0_r12_h_a_one_checked

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
