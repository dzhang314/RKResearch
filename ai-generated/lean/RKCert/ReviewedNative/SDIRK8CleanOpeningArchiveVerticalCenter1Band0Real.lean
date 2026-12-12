module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1Band0RealLow
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1Band0RealStrip1
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1Band0RealStrip2
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1Band0RealStrip3

@[expose] public section

/-! Assemble the four already checked q0 real strips into one
band witness. The only new finite check is the empty tail shape.
No strip value is recomputed, and the full packed value is not
stored as a second literal. No other band or projection is read. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter1Model
open RegularClock
open IntegerPolyRootReplay

def centerOnePackedRadix : ℕ := 26959946667150639794667015087019630673637144422540572481103610249216

def centerOneBand0RealStrips : List (ℤ×ℕ) :=
  [centerOneBand0RealLowData,centerOneBand0RealStrip1Data,
    centerOneBand0RealStrip2Data,centerOneBand0RealStrip3Data]

def centerOneBand0RealData : ℤ×ℕ :=
  joinDiagonalStrips (centerOnePackedRadix:ℤ) 8 centerOneBand0RealStrips

private theorem final_tail_empty :
    emptyDiagonals (mapDiagonalLists (List.drop 8)
      (mapDiagonalLists (List.drop 8) (mapDiagonalLists (List.drop 8)
        (mapDiagonalLists (List.drop 8) [SymmetricSource.q0]))))=true := by
  decide

private theorem center_one_band0_real_strips :
    DiagonalStripsFit centerOnePackedRadix Zsqrtd.re 0 8 centerOneBand0RealStrips
      [SymmetricSource.q0] := by
  have h₃:=center_one_band0_real_strip3_prepend (vs:=[]) final_tail_empty
  have h₂:=center_one_band0_real_strip2_prepend h₃
  have h₁:=center_one_band0_real_strip1_prepend h₂
  exact ⟨center_one_band0_real_low_fit.1,center_one_band0_real_low_fit.2,h₁⟩

/-- The first real band can be attached to any separately checked
suffix with the next outer index exactly one. -/
theorem center_one_band0_real_prepend {ps : List (List (List ZP))} {vs : List (ℤ×ℕ)}
    (tail : BandsFit centerOnePackedRadix Zsqrtd.re 1 ps vs) :
    BandsFit centerOnePackedRadix Zsqrtd.re 0 ([SymmetricSource.q0]::ps)
      (centerOneBand0RealData::vs) :=
  bands_fit_cons_of_diagonal_strips centerOnePackedRadix Zsqrtd.re 0 8
    center_one_band0_real_strips tail

theorem center_one_band0_real_fit :
    BandsFit centerOnePackedRadix Zsqrtd.re 0 [[SymmetricSource.q0]]
      [centerOneBand0RealData] :=
  center_one_band0_real_prepend trivial

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter1Model
