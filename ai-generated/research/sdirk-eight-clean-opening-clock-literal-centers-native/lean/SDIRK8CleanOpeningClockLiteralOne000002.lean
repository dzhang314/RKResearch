module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningClockLiteralPilot

@[expose] public section

/-! Exact signed-radix checks on a bounded group of literal
centered tensor slices. The original-tableau fit is separate. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.LightClock
open IntegerPolyRootReplay.QuadraticAffine Polynomial

def one_slice_000_boundary : Base := ⟨39296588282808106533977881313280000000,27786884048330083302898453708800000000⟩

theorem one_slice_000_bound : centeredBound opening 1 1 0 pilotRadix one_slice_000_boundary=true := by decide

theorem one_slice_000_re : centeredRe opening 1 1 0 pilotRadix 3 one_slice_000_boundary=true := by decide

theorem one_slice_000_im : centeredIm opening 1 1 0 pilotRadix 3 one_slice_000_boundary=true := by decide

theorem one_slice_000_prefix :
    ∀n<4,(centeredSlicePolynomial opening 1 1 0).coeff n=if n=3 then one_slice_000_boundary else 0 :=
  literal_slice_prefix opening 1 1 0 pilotRadix 3 one_slice_000_boundary
    one_slice_000_bound one_slice_000_re one_slice_000_im

def one_slice_001_boundary : Base := ⟨58944882424212159800966821969920000000,41680326072495124954347680563200000000⟩

theorem one_slice_001_bound : centeredBound opening 1 1 1 pilotRadix one_slice_001_boundary=true := by decide

theorem one_slice_001_re : centeredRe opening 1 1 1 pilotRadix 2 one_slice_001_boundary=true := by decide

theorem one_slice_001_im : centeredIm opening 1 1 1 pilotRadix 2 one_slice_001_boundary=true := by decide

theorem one_slice_001_prefix :
    ∀n<3,(centeredSlicePolynomial opening 1 1 1).coeff n=if n=2 then one_slice_001_boundary else 0 :=
  literal_slice_prefix opening 1 1 1 pilotRadix 2 one_slice_001_boundary
    one_slice_001_bound one_slice_001_re one_slice_001_im

def one_slice_002_boundary : Base := ⟨26402395252511696577516389007360000000,18669312719971774719134898585600000000⟩

theorem one_slice_002_bound : centeredBound opening 1 1 2 pilotRadix one_slice_002_boundary=true := by decide

theorem one_slice_002_re : centeredRe opening 1 1 2 pilotRadix 1 one_slice_002_boundary=true := by decide

theorem one_slice_002_im : centeredIm opening 1 1 2 pilotRadix 1 one_slice_002_boundary=true := by decide

theorem one_slice_002_prefix :
    ∀n<2,(centeredSlicePolynomial opening 1 1 2).coeff n=if n=1 then one_slice_002_boundary else 0 :=
  literal_slice_prefix opening 1 1 2 pilotRadix 1 one_slice_002_boundary
    one_slice_002_bound one_slice_002_re one_slice_002_im

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.LightClock
