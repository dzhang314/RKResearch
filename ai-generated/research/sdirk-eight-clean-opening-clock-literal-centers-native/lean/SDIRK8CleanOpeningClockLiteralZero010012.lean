module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningClockLiteralPilot

@[expose] public section

/-! Exact signed-radix checks on a bounded group of literal
centered tensor slices. The original-tableau fit is separate. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.LightClock
open IntegerPolyRootReplay.QuadraticAffine Polynomial

def zero_slice_010_boundary : Base := ⟨1709208523163952896743177023651840000,1208592937019732663327277868646400000⟩

theorem zero_slice_010_bound : centeredBound opening 0 1 10 pilotRadix zero_slice_010_boundary=true := by decide

theorem zero_slice_010_re : centeredRe opening 0 1 10 pilotRadix 2 zero_slice_010_boundary=true := by decide

theorem zero_slice_010_im : centeredIm opening 0 1 10 pilotRadix 2 zero_slice_010_boundary=true := by decide

theorem zero_slice_010_prefix :
    ∀n<3,(centeredSlicePolynomial opening 0 1 10).coeff n=if n=2 then zero_slice_010_boundary else 0 :=
  literal_slice_prefix opening 0 1 10 pilotRadix 2 zero_slice_010_boundary
    zero_slice_010_bound zero_slice_010_re zero_slice_010_im

def zero_slice_011_boundary : Base := ⟨144473624646695865594307191767040000,102158279675795559474904065638400000⟩

theorem zero_slice_011_bound : centeredBound opening 0 1 11 pilotRadix zero_slice_011_boundary=true := by decide

theorem zero_slice_011_re : centeredRe opening 0 1 11 pilotRadix 1 zero_slice_011_boundary=true := by decide

theorem zero_slice_011_im : centeredIm opening 0 1 11 pilotRadix 1 zero_slice_011_boundary=true := by decide

theorem zero_slice_011_prefix :
    ∀n<2,(centeredSlicePolynomial opening 0 1 11).coeff n=if n=1 then zero_slice_011_boundary else 0 :=
  literal_slice_prefix opening 0 1 11 pilotRadix 1 zero_slice_011_boundary
    zero_slice_011_bound zero_slice_011_re zero_slice_011_im

def zero_slice_012_boundary : Base := ⟨5584095689469330331358912839680000,3948551928258545473125403852800000⟩

theorem zero_slice_012_bound : centeredBound opening 0 1 12 pilotRadix zero_slice_012_boundary=true := by decide

theorem zero_slice_012_re : centeredRe opening 0 1 12 pilotRadix 0 zero_slice_012_boundary=true := by decide

theorem zero_slice_012_im : centeredIm opening 0 1 12 pilotRadix 0 zero_slice_012_boundary=true := by decide

theorem zero_slice_012_prefix :
    ∀n<1,(centeredSlicePolynomial opening 0 1 12).coeff n=if n=0 then zero_slice_012_boundary else 0 :=
  literal_slice_prefix opening 0 1 12 pilotRadix 0 zero_slice_012_boundary
    zero_slice_012_bound zero_slice_012_re zero_slice_012_im

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.LightClock
