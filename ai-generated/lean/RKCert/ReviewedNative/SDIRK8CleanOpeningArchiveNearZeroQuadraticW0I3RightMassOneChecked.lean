module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3RightMassOneData

@[expose] public section

/-! Exactly one reflected carry for the right mass output. Its read is about the two supplied dot tapes; it does not prove the tapes' physical fits. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace

open IntegerPolyRootReplay (eval)

theorem quadratic_W0_I3_right_mass_one_checked :
    quadraticW0I3RightMassOneCheck quadraticW0I3RightMassOneBase
      quadraticW0I3RightMassN quadraticW0I3RightMassW
      quadraticW0I3RightMassOneRemainder quadraticW0I3RightMassOneHigh = true := by
  decide

theorem quadratic_W0_I3_right_mass_one_checked_read {R : Type*} [CommRing R]
    (t : R) (nil : t^16 = 0) :
    IntegerPolyRootReplay.Packing.read t
        (quadraticW0I3RightMassExpr quadraticW0I3RightMassN quadraticW0I3RightMassW 1) =
      eval quadraticW0I3RightMassOneRemainder t :=
  quadratic_W0_I3_right_mass_limb_one_read t quadraticW0I3RightMassOneBase
    quadraticW0I3RightMassN quadraticW0I3RightMassW
    quadraticW0I3RightMassOneRemainder quadraticW0I3RightMassOneHigh nil
    quadratic_W0_I3_right_mass_one_checked

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
