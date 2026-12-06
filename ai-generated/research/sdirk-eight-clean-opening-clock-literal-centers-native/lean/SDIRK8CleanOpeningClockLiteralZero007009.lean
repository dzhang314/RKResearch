module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningClockLiteralPilot

@[expose] public section

/-! Exact signed-radix checks on a bounded group of literal
centered tensor slices. The original-tableau fit is separate. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.LightClock
open IntegerPolyRootReplay.QuadraticAffine Polynomial

def zero_slice_007_boundary : Base := ⟨200193394783873025994322148012851200000,141558106980363488325677510295552000000⟩

theorem zero_slice_007_bound : centeredBound opening 0 1 7 pilotRadix zero_slice_007_boundary=true := by decide

theorem zero_slice_007_re : centeredRe opening 0 1 7 pilotRadix 5 zero_slice_007_boundary=true := by decide

theorem zero_slice_007_im : centeredIm opening 0 1 7 pilotRadix 5 zero_slice_007_boundary=true := by decide

theorem zero_slice_007_prefix :
    ∀n<6,(centeredSlicePolynomial opening 0 1 7).coeff n=if n=5 then zero_slice_007_boundary else 0 :=
  literal_slice_prefix opening 0 1 7 pilotRadix 5 zero_slice_007_boundary
    zero_slice_007_bound zero_slice_007_re zero_slice_007_im

def zero_slice_008_boundary : Base := ⟨58820131350298483272287527108608000000,41592113742182965959735304519680000000⟩

theorem zero_slice_008_bound : centeredBound opening 0 1 8 pilotRadix zero_slice_008_boundary=true := by decide

theorem zero_slice_008_re : centeredRe opening 0 1 8 pilotRadix 4 zero_slice_008_boundary=true := by decide

theorem zero_slice_008_im : centeredIm opening 0 1 8 pilotRadix 4 zero_slice_008_boundary=true := by decide

theorem zero_slice_008_prefix :
    ∀n<5,(centeredSlicePolynomial opening 0 1 8).coeff n=if n=4 then zero_slice_008_boundary else 0 :=
  literal_slice_prefix opening 0 1 8 pilotRadix 4 zero_slice_008_boundary
    zero_slice_008_bound zero_slice_008_re zero_slice_008_im

def zero_slice_009_boundary : Base := ⟨12225605243540299810570896408576000000,8644808370591581472012852264960000000⟩

theorem zero_slice_009_bound : centeredBound opening 0 1 9 pilotRadix zero_slice_009_boundary=true := by decide

theorem zero_slice_009_re : centeredRe opening 0 1 9 pilotRadix 3 zero_slice_009_boundary=true := by decide

theorem zero_slice_009_im : centeredIm opening 0 1 9 pilotRadix 3 zero_slice_009_boundary=true := by decide

theorem zero_slice_009_prefix :
    ∀n<4,(centeredSlicePolynomial opening 0 1 9).coeff n=if n=3 then zero_slice_009_boundary else 0 :=
  literal_slice_prefix opening 0 1 9 pilotRadix 3 zero_slice_009_boundary
    zero_slice_009_bound zero_slice_009_re zero_slice_009_im

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.LightClock
