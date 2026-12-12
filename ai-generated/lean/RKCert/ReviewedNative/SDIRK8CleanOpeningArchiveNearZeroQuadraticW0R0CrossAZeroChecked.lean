module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R0CrossAZeroData

@[expose] public section

/-! The single exact signed cross check at radical limb zero.
The checked high tape is killed only modulo the time ideal. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open IntegerPolyRootReplay (eval)

theorem quadratic_w0_r0_cross_a_zero_checked :
    quadraticW0R0CrossAPilotCheck quadraticW0R0CrossAZeroBase
      quadraticW0R0CrossAZeroRemainder quadraticW0R0CrossAZeroCarry=true := by
  decide

theorem quadratic_w0_r0_cross_a_zero_read {R : Type*} [CommRing R] (t : R) (nil : t^33=0) :
    IntegerPolyRootReplay.Packing.read t
      (quadraticR0CrossExpr quadraticW0C1MassTape quadraticW0C2ClockRemainder
        quadraticW0C1ClockTape quadraticW0C2MassRemainder 0)=
        eval quadraticW0R0CrossAZeroRemainder t :=
  quadratic_r0_cross_limb_read t quadraticW0R0CrossAZeroBase
    quadraticW0C1MassTape quadraticW0C2ClockRemainder
    quadraticW0C1ClockTape quadraticW0C2MassRemainder
    quadraticW0R0CrossAZeroRemainder quadraticW0R0CrossAZeroCarry 0 nil
    quadratic_w0_r0_cross_a_zero_checked

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
