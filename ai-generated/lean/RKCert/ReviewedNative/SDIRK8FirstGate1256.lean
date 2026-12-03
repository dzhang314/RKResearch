module

public import RKCert.ReviewedNative.GradedIntegralFirstClockCommonRoot
public import RKCert.ReviewedNative.SDIRK8FirstFeedPacked1256
public import RKCert.ReviewedNative.SDIRK8FirstFeedBezoutC
public import RKCert.ReviewedNative.SDIRK8RegionalQuartetsB

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.FirstFeedCircuit
open SmallProjectiveCubicCut IntegerPolyRootReplay IntegerPolyRootReplay.Packing PackedCuts ShiftedWords CubicReads GradedPathHeight GradedPathHeight.Profile
open RKCert.Portable.SDIRK8DepthSevenRealDiagonals
variable {K : Type*} [Field K] [CharZero K]

/-- All row incidences in this layout are literal homogeneous words.
A vanishing moving pair or specialized cubic leading coefficient is allowed. -/
theorem heightGate1256 (g x y z w : K) (strict : g≠0) (tall : L g≠0)
    (rows : FiveCuts g 1 2 5 6 x y z w) (feed : liveCubic g x=0) :
    False := by
  have f : (firstCubic g 1 5 6).eval x=0 := by
    apply right_cubic_vanishes g 1 5 6 x z w
    · simpa only [covariance,mask0_0,mask1_5,mask1_0,mask0_5,bil] using rows.ac
    · simpa only [covariance,mask0_0,mask1_6,mask1_0,mask0_6,bil] using rows.ad
    · simpa only [covariance,mask0_0,mask1_56,mask1_0,mask0_56,rightTri] using rows.acd
  have source:=bezout_det_of_common_root _ _ x f ((jPoly_spec g x).trans feed)
  have excluded:=disjointC g (first_factor1256 g strict tall source)
  obtain first|rest:=region1256 g strict tall (at1256 g x y z w rows)
  · exact excluded (show eval d9 g*(eval d24 g*eval d33 g)=0 by rw [first,zero_mul])
  · exact excluded (show eval d9 g*(eval d24 g*eval d33 g)=0 by
      rw [show eval d24 g*eval d33 g=0 from rest,mul_zero])

end RKResearch.Certified.Graded.IntegralWord.FirstFeedCircuit
