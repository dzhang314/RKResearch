module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3MiddleLeftMassOneData

@[expose] public section

/-! One packed carry check on the two emitted dot fixtures. This does not pay their actual reads. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace

open IntegerPolyRootReplay (eval)

theorem quadratic_W0_I3_left_mass_one_checked :
    quadraticW0I3MiddleLeftMassOneCheck quadraticW0I3MiddleLeftMassOneBase
      quadraticW0I3MiddleLeftMassClockTape quadraticW0I3MiddleLeftMassWedgeTape
      quadraticW0I3MiddleLeftMassOneRemainder quadraticW0I3MiddleLeftMassOneHigh=true := by
  decide

theorem quadratic_W0_I3_left_mass_one_checked_read {R : Type*} [CommRing R] (t : R) (nil : t^16=0) :
    IntegerPolyRootReplay.Packing.read t (quadraticW0I3MiddleLeftMassExpr
      quadraticW0I3MiddleLeftMassClockTape quadraticW0I3MiddleLeftMassWedgeTape 1)=
      eval quadraticW0I3MiddleLeftMassOneRemainder t :=
  quadratic_W0_I3_left_mass_limb_one_read t quadraticW0I3MiddleLeftMassOneBase
    quadraticW0I3MiddleLeftMassClockTape quadraticW0I3MiddleLeftMassWedgeTape
    quadraticW0I3MiddleLeftMassOneRemainder quadraticW0I3MiddleLeftMassOneHigh nil
    quadratic_W0_I3_left_mass_one_checked

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
