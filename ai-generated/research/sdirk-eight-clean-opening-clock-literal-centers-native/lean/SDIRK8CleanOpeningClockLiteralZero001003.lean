module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningClockLiteralPilot

@[expose] public section

/-! Exact signed-radix checks on a bounded group of literal
centered tensor slices. The original-tableau fit is separate. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.LightClock
open IntegerPolyRootReplay.QuadraticAffine Polynomial

def zero_slice_001_boundary : Base := ⟨235779529696848639203867287879680000000,166721304289980499817390722252800000000⟩

theorem zero_slice_001_bound : centeredBound opening 0 1 1 pilotRadix zero_slice_001_boundary=true := by decide

theorem zero_slice_001_re : centeredRe opening 0 1 1 pilotRadix 11 zero_slice_001_boundary=true := by decide

theorem zero_slice_001_im : centeredIm opening 0 1 1 pilotRadix 11 zero_slice_001_boundary=true := by decide

theorem zero_slice_001_prefix :
    ∀n<12,(centeredSlicePolynomial opening 0 1 1).coeff n=if n=11 then zero_slice_001_boundary else 0 :=
  literal_slice_prefix opening 0 1 1 pilotRadix 11 zero_slice_001_boundary
    zero_slice_001_bound zero_slice_001_re zero_slice_001_im

def zero_slice_002_boundary : Base := ⟨642485852237421790773894149308416000000,454306102869091987824395534991360000000⟩

theorem zero_slice_002_bound : centeredBound opening 0 1 2 pilotRadix zero_slice_002_boundary=true := by decide

theorem zero_slice_002_re : centeredRe opening 0 1 2 pilotRadix 10 zero_slice_002_boundary=true := by decide

theorem zero_slice_002_im : centeredIm opening 0 1 2 pilotRadix 10 zero_slice_002_boundary=true := by decide

theorem zero_slice_002_prefix :
    ∀n<11,(centeredSlicePolynomial opening 0 1 2).coeff n=if n=10 then zero_slice_002_boundary else 0 :=
  literal_slice_prefix opening 0 1 2 pilotRadix 10 zero_slice_002_boundary
    zero_slice_002_bound zero_slice_002_re zero_slice_002_im

def zero_slice_003_boundary : Base := ⟨1051116905632663094500687274311680000000,743251891687305357462562720972800000000⟩

theorem zero_slice_003_bound : centeredBound opening 0 1 3 pilotRadix zero_slice_003_boundary=true := by decide

theorem zero_slice_003_re : centeredRe opening 0 1 3 pilotRadix 9 zero_slice_003_boundary=true := by decide

theorem zero_slice_003_im : centeredIm opening 0 1 3 pilotRadix 9 zero_slice_003_boundary=true := by decide

theorem zero_slice_003_prefix :
    ∀n<10,(centeredSlicePolynomial opening 0 1 3).coeff n=if n=9 then zero_slice_003_boundary else 0 :=
  literal_slice_prefix opening 0 1 3 pilotRadix 9 zero_slice_003_boundary
    zero_slice_003_bound zero_slice_003_re zero_slice_003_im

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.LightClock
