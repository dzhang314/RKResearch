module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1ImagStripeAssembly

@[expose] public section

/-! Pay the two independent coefficient-norm inequalities at the
same radix as the signed tape reads. Each certified bound feeds
its original integral packing check, without evaluating either
full packed expression or invoking the factor transfer. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter1Model
open VerticalCenter2Cross (mulReal mulImag)
open IntegerPolyRootReplay.Packing

/-- Separate real carry bound. The left summands are certified
band norm bounds; the right norm is the original product bound. -/
theorem center_one_real_norm_guard :
    (centerOneAllRealValues.map Prod.snd).sum+centerOneRhsRealBound<centerOnePackedRadix := by
  decide

/-- Separate imaginary carry bound, with its own weighted terms. -/
theorem center_one_imag_norm_guard :
    (centerOneAllImagValues.map Prod.snd).sum+centerOneRhsImagBound<centerOnePackedRadix := by
  decide

theorem center_one_real_packing_checked :
    equalCheck centerOnePackedRadix (centerOneTensorPart Zsqrtd.re)
      (mulReal centerOneCubicQ actualH1)=true :=
  center_one_check_of_bands centerOnePackedRadix Zsqrtd.re
    (mulReal centerOneCubicQ actualH1) centerOneAllRealValues center_one_all_real_fit
    center_one_real_packed_read
    (by simpa only [center_one_rhs_real_bound_read] using center_one_real_norm_guard)

theorem center_one_imag_packing_checked :
    equalCheck centerOnePackedRadix (centerOneTensorPart Zsqrtd.im)
      (mulImag centerOneCubicQ actualH1)=true :=
  center_one_check_of_bands centerOnePackedRadix Zsqrtd.im
    (mulImag centerOneCubicQ actualH1) centerOneAllImagValues center_one_all_imag_fit
    center_one_imag_packed_read
    (by simpa only [center_one_rhs_imag_bound_read] using center_one_imag_norm_guard)

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter1Model
