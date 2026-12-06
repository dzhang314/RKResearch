module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningClockLiteralPilot

@[expose] public section

/-! Exact signed-radix checks on a bounded group of literal
centered tensor slices. The original-tableau fit is separate. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.LightClock
open IntegerPolyRootReplay.QuadraticAffine Polynomial

def half_slice_003_boundary : Base := ⟨39446957880829055921225245655040000000,27893211410759917805333014118400000000⟩

theorem half_slice_003_bound : centeredBound opening 1 2 3 pilotRadix half_slice_003_boundary=true := by decide

theorem half_slice_003_re : centeredRe opening 1 2 3 pilotRadix 0 half_slice_003_boundary=true := by decide

theorem half_slice_003_im : centeredIm opening 1 2 3 pilotRadix 0 half_slice_003_boundary=true := by decide

theorem half_slice_003_prefix :
    ∀n<1,(centeredSlicePolynomial opening 1 2 3).coeff n=if n=0 then half_slice_003_boundary else 0 :=
  literal_slice_prefix opening 1 2 3 pilotRadix 0 half_slice_003_boundary
    half_slice_003_bound half_slice_003_re half_slice_003_im

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.LightClock
