module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningClockLiteralPilot

@[expose] public section

/-! Exact signed-radix checks on a bounded group of literal
centered tensor slices. The original-tableau fit is separate. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.LightClock
open IntegerPolyRootReplay.QuadraticAffine Polynomial

def half_slice_000_boundary : Base := ⟨-314372706262464852271823050506240000000,-222295072386640666423187629670400000000⟩

theorem half_slice_000_bound : centeredBound opening 1 2 0 pilotRadix half_slice_000_boundary=true := by decide

theorem half_slice_000_re : centeredRe opening 1 2 0 pilotRadix 3 half_slice_000_boundary=true := by decide

theorem half_slice_000_im : centeredIm opening 1 2 0 pilotRadix 3 half_slice_000_boundary=true := by decide

theorem half_slice_000_prefix :
    ∀n<4,(centeredSlicePolynomial opening 1 2 0).coeff n=if n=3 then half_slice_000_boundary else 0 :=
  literal_slice_prefix opening 1 2 0 pilotRadix 3 half_slice_000_boundary
    half_slice_000_bound half_slice_000_re half_slice_000_im

def half_slice_001_boundary : Base := ⟨471559059393697278407734575759360000000,333442608579960999634781444505600000000⟩

theorem half_slice_001_bound : centeredBound opening 1 2 1 pilotRadix half_slice_001_boundary=true := by decide

theorem half_slice_001_re : centeredRe opening 1 2 1 pilotRadix 2 half_slice_001_boundary=true := by decide

theorem half_slice_001_im : centeredIm opening 1 2 1 pilotRadix 2 half_slice_001_boundary=true := by decide

theorem half_slice_001_prefix :
    ∀n<3,(centeredSlicePolynomial opening 1 2 1).coeff n=if n=2 then half_slice_001_boundary else 0 :=
  literal_slice_prefix opening 1 2 1 pilotRadix 2 half_slice_001_boundary
    half_slice_001_bound half_slice_001_re half_slice_001_im

def half_slice_002_boundary : Base := ⟨-236080268892890537978362016563200000000,-166933959014840168822259843072000000000⟩

theorem half_slice_002_bound : centeredBound opening 1 2 2 pilotRadix half_slice_002_boundary=true := by decide

theorem half_slice_002_re : centeredRe opening 1 2 2 pilotRadix 1 half_slice_002_boundary=true := by decide

theorem half_slice_002_im : centeredIm opening 1 2 2 pilotRadix 1 half_slice_002_boundary=true := by decide

theorem half_slice_002_prefix :
    ∀n<2,(centeredSlicePolynomial opening 1 2 2).coeff n=if n=1 then half_slice_002_boundary else 0 :=
  literal_slice_prefix opening 1 2 2 pilotRadix 1 half_slice_002_boundary
    half_slice_002_bound half_slice_002_re half_slice_002_im

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.LightClock
