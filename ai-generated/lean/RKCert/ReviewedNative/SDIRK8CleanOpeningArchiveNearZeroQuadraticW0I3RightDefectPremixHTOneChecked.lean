module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3RightDefectPremixHTOneData

@[expose] public section

/-! One genuine source-cone checkpoint, premix row 0 and radical limb 1.
There is no marked, mixed-row, or final defect computation. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open IntegerPolyRootReplay (eval)
open IntegerPolyRootReplay.Packing (lowEqualCheck read_of_low_packed)

theorem quadratic_W0_I3_right_defect_premix_HT_one_checked :
    lowEqualCheck quadraticI3DefectLiteralBase 16 (quadraticI3DefectPremixOperands 0 1)
      quadraticW0I3RightDefectPremixHTOneRemainder=true := by
  decide

theorem quadratic_W0_I3_right_defect_premix_HT_one_read {R : Type*} [CommRing R] (t : R) (nil : t^16=0) :
    IntegerPolyRootReplay.Packing.read t (quadraticI3DefectPremixOperands 0 1)=
      eval quadraticW0I3RightDefectPremixHTOneRemainder t :=
  read_of_low_packed t nil quadratic_W0_I3_right_defect_premix_HT_one_checked

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
