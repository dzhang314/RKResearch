module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningClockLiteralPilot

@[expose] public section

/-! Exact signed-radix checks on a bounded group of literal
centered tensor slices. The original-tableau fit is separate. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.LightClock
open IntegerPolyRootReplay.QuadraticAffine Polynomial

def zero_slice_004_boundary : Base := ⟨1149786094307387394648246702833664000000,813021544083486539415622715965440000000⟩

theorem zero_slice_004_bound : centeredBound opening 0 1 4 pilotRadix zero_slice_004_boundary=true := by decide

theorem zero_slice_004_re : centeredRe opening 0 1 4 pilotRadix 8 zero_slice_004_boundary=true := by decide

theorem zero_slice_004_im : centeredIm opening 0 1 4 pilotRadix 8 zero_slice_004_boundary=true := by decide

theorem zero_slice_004_prefix :
    ∀n<9,(centeredSlicePolynomial opening 0 1 4).coeff n=if n=8 then zero_slice_004_boundary else 0 :=
  literal_slice_prefix opening 0 1 4 pilotRadix 8 zero_slice_004_boundary
    zero_slice_004_bound zero_slice_004_re zero_slice_004_im

def zero_slice_005_boundary : Base := ⟨886017770098906042831403332141056000000,626509173399899510878412482805760000000⟩

theorem zero_slice_005_bound : centeredBound opening 0 1 5 pilotRadix zero_slice_005_boundary=true := by decide

theorem zero_slice_005_re : centeredRe opening 0 1 5 pilotRadix 7 zero_slice_005_boundary=true := by decide

theorem zero_slice_005_im : centeredIm opening 0 1 5 pilotRadix 7 zero_slice_005_boundary=true := by decide

theorem zero_slice_005_prefix :
    ∀n<8,(centeredSlicePolynomial opening 0 1 5).coeff n=if n=7 then zero_slice_005_boundary else 0 :=
  literal_slice_prefix opening 0 1 5 pilotRadix 7 zero_slice_005_boundary
    zero_slice_005_bound zero_slice_005_re zero_slice_005_im

def zero_slice_006_boundary : Base := ⟨493379804379398070081295808357990400000,348872205327704924349551905603584000000⟩

theorem zero_slice_006_bound : centeredBound opening 0 1 6 pilotRadix zero_slice_006_boundary=true := by decide

theorem zero_slice_006_re : centeredRe opening 0 1 6 pilotRadix 6 zero_slice_006_boundary=true := by decide

theorem zero_slice_006_im : centeredIm opening 0 1 6 pilotRadix 6 zero_slice_006_boundary=true := by decide

theorem zero_slice_006_prefix :
    ∀n<7,(centeredSlicePolynomial opening 0 1 6).coeff n=if n=6 then zero_slice_006_boundary else 0 :=
  literal_slice_prefix opening 0 1 6 pilotRadix 6 zero_slice_006_boundary
    zero_slice_006_bound zero_slice_006_re zero_slice_006_im

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.LightClock
