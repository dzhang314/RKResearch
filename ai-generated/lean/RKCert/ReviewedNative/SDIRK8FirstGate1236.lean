module

public import RKCert.ReviewedNative.GradedIntegralFirstClockCommonRoot
public import RKCert.ReviewedNative.SDIRK8FirstFeedPacked1236
public import RKCert.ReviewedNative.SDIRK8FirstFeedBezoutA
public import RKCert.ReviewedNative.SDIRK8RegionalQuartetsA

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.FirstFeedCircuit
open SmallProjectiveCubicCut IntegerPolyRootReplay IntegerPolyRootReplay.Packing PackedCuts ShiftedWords CubicReads GradedPathHeight GradedPathHeight.Profile
open RKCert.Portable.SDIRK8DepthSevenRealDiagonals
variable {K : Type*} [Field K] [CharZero K]

/-- All row incidences in this layout are literal homogeneous words.
A vanishing moving pair or specialized cubic leading coefficient is allowed. -/
theorem heightGate1236 (g x y z w : K) (strict : g≠0) (tall : L g≠0)
    (rows : FiveCuts g 1 2 3 6 x y z w) (feed : liveCubic g x=0) :
    eval d42 g=0 := by
  have f : (firstCubic g 1 3 6).eval x=0 := by
    apply right_cubic_vanishes g 1 3 6 x z w
    · simpa only [covariance,mask0_0,mask1_3,mask1_0,mask0_3,bil] using rows.ac
    · simpa only [covariance,mask0_0,mask1_6,mask1_0,mask0_6,bil] using rows.ad
    · simpa only [covariance,mask0_0,mask1_36,mask1_0,mask0_36,rightTri] using rows.acd
  have source:=bezout_det_of_common_root _ _ x f ((jPoly_spec g x).trans feed)
  have excluded:=disjointA g (first_factor1236 g strict tall source)
  obtain first|rest:=region1236 g strict tall (at1236 g x y z w rows)
  · exact False.elim (excluded (show eval d9 g*eval d39 g=0 by rw [first,zero_mul]))
  · change eval d39 g*eval d42 g=0 at rest
    rcases mul_eq_zero.mp rest with other|ok
    · exact False.elim (excluded (show eval d9 g*eval d39 g=0 by rw [other,mul_zero]))
    · exact ok

end RKResearch.Certified.Graded.IntegralWord.FirstFeedCircuit
