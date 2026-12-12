module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R0CrossBOneData

@[expose] public section

/-! One signed B cross check at radical limb 1. The high tape
is killed only by the time relation t^33=0. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open IntegerPolyRootReplay (eval)

theorem quadratic_w0_r0_cross_b_one_checked :
    quadraticW0R0CrossBLimbCheck 1 quadraticW0R0CrossBOneBase
      quadraticW0R0CrossBOneRemainder quadraticW0R0CrossBOneCarry=true := by
  decide

theorem quadratic_w0_r0_cross_b_one_read {R : Type*} [CommRing R] (t : R) (nil : t^33=0) :
    IntegerPolyRootReplay.Packing.read t
      (quadraticR0CrossExpr quadraticW0C1ClockTape quadraticW0C2StrictRemainder
        quadraticW0C1StrictTape quadraticW0C2ClockRemainder 1)=
        eval quadraticW0R0CrossBOneRemainder t :=
  quadratic_r0_cross_limb_read t quadraticW0R0CrossBOneBase
    quadraticW0C1ClockTape quadraticW0C2StrictRemainder
    quadraticW0C1StrictTape quadraticW0C2ClockRemainder
    quadraticW0R0CrossBOneRemainder quadraticW0R0CrossBOneCarry 1 nil
    quadratic_w0_r0_cross_b_one_checked

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
