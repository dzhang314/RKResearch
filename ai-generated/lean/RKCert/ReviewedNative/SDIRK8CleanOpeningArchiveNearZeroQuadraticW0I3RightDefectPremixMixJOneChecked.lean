module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3RightDefectPremixMixJOneData

@[expose] public section

/-! A selected, actual mixed frozen-J source checkpoint.
No HT replay, final cross or original marked check. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace

open IntegerPolyRootReplay (eval)
open IntegerPolyRootReplay.Packing (lowEqualCheck read_of_low_packed)

theorem quadratic_W0_I3_right_defect_premix_mixJ_one_checked :
    lowEqualCheck quadraticI3DefectLiteralBase 16 (quadraticI3DefectPremixOperands 1 1)
      quadraticW0I3RightDefectPremixMixJOneRemainder=true := by
  decide

theorem quadratic_W0_I3_right_defect_premix_mixJ_one_read {R : Type*} [CommRing R] (t : R)
    (nil : t^16=0) :
    IntegerPolyRootReplay.Packing.read t (quadraticI3DefectPremixOperands 1 1)=
      eval quadraticW0I3RightDefectPremixMixJOneRemainder t :=
  read_of_low_packed t nil quadratic_W0_I3_right_defect_premix_mixJ_one_checked

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
