module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningClockLiteralPilot

@[expose] public section

/-! Exact signed-radix checks on a bounded group of literal
centered tensor slices. The original-tableau fit is separate. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.LightClock
open IntegerPolyRootReplay.QuadraticAffine Polynomial

def one_slice_003_boundary : Base := ⟨3377050555553821655263724175360000000,2387935347903366533842835865600000000⟩

theorem one_slice_003_bound : centeredBound opening 1 1 3 pilotRadix one_slice_003_boundary=true := by decide

theorem one_slice_003_re : centeredRe opening 1 1 3 pilotRadix 0 one_slice_003_boundary=true := by decide

theorem one_slice_003_im : centeredIm opening 1 1 3 pilotRadix 0 one_slice_003_boundary=true := by decide

theorem one_slice_003_prefix :
    ∀n<1,(centeredSlicePolynomial opening 1 1 3).coeff n=if n=0 then one_slice_003_boundary else 0 :=
  literal_slice_prefix opening 1 1 3 pilotRadix 0 one_slice_003_boundary
    one_slice_003_bound one_slice_003_re one_slice_003_im

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.LightClock
