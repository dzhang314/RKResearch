module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R12HCrossZeroData

@[expose] public section

/-! Only the constant radical limb of H.a, from the accepted
32-slot carry checker. The read takes no physical assumptions
other than the nilpotence of time. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open IntegerPolyRootReplay (eval)

theorem quadratic_w0_r12_h_a_zero_checked :
    quadraticCrossWidthLimbCheck 32 quadraticW0R12HAZeroBase
      quadraticW0C0MassTape (quadraticTapePrefix 32 quadraticW0C3ClockRemainder)
      quadraticW0C0ClockTape (quadraticTapePrefix 32 quadraticW0C3MassRemainder)
      quadraticW0R12HAZeroRemainder quadraticW0R12HAZeroCarry 0=true := by
  decide

theorem quadratic_w0_r12_h_a_zero_remainder_read {R : Type*} [CommRing R] (t : R)
    (nil : t^32=0) :
    IntegerPolyRootReplay.Packing.read t (quadraticR0CrossExpr
      quadraticW0C0MassTape (quadraticTapePrefix 32 quadraticW0C3ClockRemainder)
      quadraticW0C0ClockTape (quadraticTapePrefix 32 quadraticW0C3MassRemainder) 0)=
      eval quadraticW0R12HAZeroRemainder t :=
  quadratic_cross_width_limb_read t 32 quadraticW0R12HAZeroBase
    quadraticW0C0MassTape (quadraticTapePrefix 32 quadraticW0C3ClockRemainder)
    quadraticW0C0ClockTape (quadraticTapePrefix 32 quadraticW0C3MassRemainder)
    quadraticW0R12HAZeroRemainder quadraticW0R12HAZeroCarry 0 nil
    quadratic_w0_r12_h_a_zero_checked

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
