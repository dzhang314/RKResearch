module

public import RKCert.ReviewedNative.SDIRK8NegativeWholeResidueData

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.Legendre.Donor.LocalCubic
open IntegerPolyRootReplay NativePencilProjection

set_option maxRecDepth 4096 in
theorem whole_diagonal_match :
    SmallResidue.reduceCoeffs 1213 (IntegerPolyRootReplay.scale 122 negativeProjectionData)=
      wholeDiagonalData := by decide

theorem whole_diagonal_root {K : Type*} [CommRing K] (z : K)
    (ch : ((1213:ℤ):K)=0) (root : IntegerPolyRootReplay.eval negativeProjectionData z=0) :
    IntegerPolyRootReplay.eval wholeDiagonalData z=0 := by
  have h := SmallResidue.eval_coefficients 1213 ch
    (IntegerPolyRootReplay.scale 122 negativeProjectionData) z
  rw [whole_diagonal_match,IntegerPolyRootReplay.eval_scale,root,mul_zero] at h
  exact h

set_option maxRecDepth 4096 in
theorem whole_leading_check : wholeNegativeFibre.leadCheck 1213 negativeCarrierLead=true :=
  by decide

end RKResearch.Certified.Graded.DepthNine.Legendre.Donor.LocalCubic
