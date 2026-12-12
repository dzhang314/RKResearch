module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1Band0Real
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1Band0Imag
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1Band1Both
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1Bands23Both
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1Bands45Both
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1Bands67Both
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1Bands89Both
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1Band10Both
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1Band11Both
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1Band12Both
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1Band1314Both
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1Band1517Both
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1Band18Real
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1Band18Imag

@[expose] public section

/-! Assemble the exact band witnesses already checked. The literal
tensor band order includes [q13,q14] and [q15,q16,q17] as single
bands with their assigned outer offsets. Neither packed value is
computed here, and no complement or RHS is imported. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter1Model

def centerOneAllRealValues : List (ℤ×ℕ) :=
  [centerOneBand0RealData,centerOneBand1RealData,centerOneBand2RealData,centerOneBand3RealData,
   centerOneBand4RealData,centerOneBand5RealData,centerOneBand6RealData,centerOneBand7RealData,
   centerOneBand8RealData,centerOneBand9RealData,centerOneBand10RealData,centerOneBand11RealData,
   centerOneBand12RealData,centerOneBand13RealData,centerOneBand15RealData,centerOneBand18RealData]

theorem center_one_all_real_fit :
    BandsFit centerOnePackedRadix Zsqrtd.re 0 centerOneBands centerOneAllRealValues := by
  have h18:=center_one_band18_real_fit
  have h15:=center_one_band1517_real_prepend h18
  have h13:=center_one_band1314_real_prepend h15
  have h12:=center_one_band12_real_prepend h13
  have h11:=center_one_band11_real_prepend h12
  have h10:=center_one_band10_real_prepend h11
  have h8:=center_one_bands89_real_prepend h10
  have h6:=center_one_bands67_real_prepend h8
  have h4:=center_one_bands45_real_prepend h6
  have h2:=center_one_bands23_real_prepend h4
  have h1:=center_one_band1_real_prepend h2
  exact center_one_band0_real_prepend h1

def centerOneAllImagValues : List (ℤ×ℕ) :=
  [centerOneBand0ImagData,centerOneBand1ImagData,centerOneBand2ImagData,centerOneBand3ImagData,
   centerOneBand4ImagData,centerOneBand5ImagData,centerOneBand6ImagData,centerOneBand7ImagData,
   centerOneBand8ImagData,centerOneBand9ImagData,centerOneBand10ImagData,centerOneBand11ImagData,
   centerOneBand12ImagData,centerOneBand13ImagData,centerOneBand15ImagData,centerOneBand18ImagData]

theorem center_one_all_imag_fit :
    BandsFit centerOnePackedRadix Zsqrtd.im 0 centerOneBands centerOneAllImagValues := by
  have h18:=center_one_band18_imag_fit
  have h15:=center_one_band1517_imag_prepend h18
  have h13:=center_one_band1314_imag_prepend h15
  have h12:=center_one_band12_imag_prepend h13
  have h11:=center_one_band11_imag_prepend h12
  have h10:=center_one_band10_imag_prepend h11
  have h8:=center_one_bands89_imag_prepend h10
  have h6:=center_one_bands67_imag_prepend h8
  have h4:=center_one_bands45_imag_prepend h6
  have h2:=center_one_bands23_imag_prepend h4
  have h1:=center_one_band1_imag_prepend h2
  exact center_one_band0_imag_prepend h1

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter1Model
