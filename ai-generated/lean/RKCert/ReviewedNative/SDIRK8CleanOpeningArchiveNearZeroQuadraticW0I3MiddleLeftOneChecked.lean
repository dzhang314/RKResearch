module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3MiddleLeftOneData

@[expose] public section

/-! The sole stock carry gate for the selected z¹ core limb.
This checks its two emitted operands, not their physical dot fits. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open IntegerPolyRootReplay (eval)

theorem quadratic_W0_I3_left_one_checked :
    quadraticW0I3MiddleLeftOneCheck quadraticW0I3MiddleLeftOneBase
      quadraticW0I3MiddleLeftClockTape quadraticW0I3MiddleLeftWedgeTape
      quadraticW0I3MiddleLeftOneRemainder quadraticW0I3MiddleLeftOneHigh=true := by
  decide

theorem quadratic_W0_I3_left_one_checked_read {R : Type*} [CommRing R] (t : R) (nil : t^15=0) :
    IntegerPolyRootReplay.Packing.read t (quadraticW0I3MiddleLeftExpr
      quadraticW0I3MiddleLeftClockTape quadraticW0I3MiddleLeftWedgeTape 1)=
      eval quadraticW0I3MiddleLeftOneRemainder t :=
  quadratic_W0_I3_left_limb_one_read t quadraticW0I3MiddleLeftOneBase
    quadraticW0I3MiddleLeftClockTape quadraticW0I3MiddleLeftWedgeTape
    quadraticW0I3MiddleLeftOneRemainder quadraticW0I3MiddleLeftOneHigh nil quadratic_W0_I3_left_one_checked

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
