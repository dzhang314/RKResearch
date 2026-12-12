module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R12HCrossThreeData

@[expose] public section

/-! Only radical limb 3 of H.a, from the accepted 32-slot carry
checker. No other limb or physical residual is asserted. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open IntegerPolyRootReplay (eval)

theorem quadratic_w0_r12_h_a_three_checked :
    quadraticCrossWidthLimbCheck 32 quadraticW0R12HAThreeBase
      quadraticW0C0MassTape (quadraticTapePrefix 32 quadraticW0C3ClockRemainder)
      quadraticW0C0ClockTape (quadraticTapePrefix 32 quadraticW0C3MassRemainder)
      quadraticW0R12HAThreeRemainder quadraticW0R12HAThreeCarry 3=true := by
  decide

theorem quadratic_w0_r12_h_a_three_remainder_read {R : Type*} [CommRing R] (t : R)
    (nil : t^32=0) :
    IntegerPolyRootReplay.Packing.read t (quadraticR0CrossExpr
      quadraticW0C0MassTape (quadraticTapePrefix 32 quadraticW0C3ClockRemainder)
      quadraticW0C0ClockTape (quadraticTapePrefix 32 quadraticW0C3MassRemainder) 3)=
      eval quadraticW0R12HAThreeRemainder t :=
  quadratic_cross_width_limb_read t 32 quadraticW0R12HAThreeBase
    quadraticW0C0MassTape (quadraticTapePrefix 32 quadraticW0C3ClockRemainder)
    quadraticW0C0ClockTape (quadraticTapePrefix 32 quadraticW0C3MassRemainder)
    quadraticW0R12HAThreeRemainder quadraticW0R12HAThreeCarry 3 nil
    quadratic_w0_r12_h_a_three_checked

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
