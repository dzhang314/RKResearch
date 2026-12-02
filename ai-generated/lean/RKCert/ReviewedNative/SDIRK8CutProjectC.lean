module

public import RKCert.ReviewedNative.GradedIntegralCutProjection
public import RKCert.ReviewedNative.SDIRK8FiveCutRows
public import RKCert.ReviewedNative.SDIRK8PhysicalMarkMasks

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord
open ShiftedWords
variable {K : Type*} [Field K] [CharZero K]

theorem at2345 (g x y z w : K) (rows : FiveCuts g 2 3 4 5 x y z w) :
    projection g 2 3 4 5=0 := by
  apply projection_zero g 2 3 4 5 x y z w
  · simpa only [covariance,mask0_0,mask2_4,mask2_0,mask0_4,bil] using rows.ac
  · simpa only [covariance,mask0_0,mask2_5,mask2_0,mask0_5,bil] using rows.ad
  · simpa only [covariance,mask0_0,mask3_5,mask3_0,mask0_5,bil] using rows.bd
  · simpa only [covariance,mask0_0,mask2_45,mask2_0,mask0_45,rightTri] using rows.acd
  · simpa only [covariance,mask0_0,mask23_5,mask23_0,mask0_5,leftTri] using rows.abd

theorem at2346 (g x y z w : K) (rows : FiveCuts g 2 3 4 6 x y z w) :
    projection g 2 3 4 6=0 := by
  apply projection_zero g 2 3 4 6 x y z w
  · simpa only [covariance,mask0_0,mask2_4,mask2_0,mask0_4,bil] using rows.ac
  · simpa only [covariance,mask0_0,mask2_6,mask2_0,mask0_6,bil] using rows.ad
  · simpa only [covariance,mask0_0,mask3_6,mask3_0,mask0_6,bil] using rows.bd
  · simpa only [covariance,mask0_0,mask2_46,mask2_0,mask0_46,rightTri] using rows.acd
  · simpa only [covariance,mask0_0,mask23_6,mask23_0,mask0_6,leftTri] using rows.abd

theorem at2356 (g x y z w : K) (rows : FiveCuts g 2 3 5 6 x y z w) :
    projection g 2 3 5 6=0 := by
  apply projection_zero g 2 3 5 6 x y z w
  · simpa only [covariance,mask0_0,mask2_5,mask2_0,mask0_5,bil] using rows.ac
  · simpa only [covariance,mask0_0,mask2_6,mask2_0,mask0_6,bil] using rows.ad
  · simpa only [covariance,mask0_0,mask3_6,mask3_0,mask0_6,bil] using rows.bd
  · simpa only [covariance,mask0_0,mask2_56,mask2_0,mask0_56,rightTri] using rows.acd
  · simpa only [covariance,mask0_0,mask23_6,mask23_0,mask0_6,leftTri] using rows.abd

theorem at2456 (g x y z w : K) (rows : FiveCuts g 2 4 5 6 x y z w) :
    projection g 2 4 5 6=0 := by
  apply projection_zero g 2 4 5 6 x y z w
  · simpa only [covariance,mask0_0,mask2_5,mask2_0,mask0_5,bil] using rows.ac
  · simpa only [covariance,mask0_0,mask2_6,mask2_0,mask0_6,bil] using rows.ad
  · simpa only [covariance,mask0_0,mask4_6,mask4_0,mask0_6,bil] using rows.bd
  · simpa only [covariance,mask0_0,mask2_56,mask2_0,mask0_56,rightTri] using rows.acd
  · simpa only [covariance,mask0_0,mask24_6,mask24_0,mask0_6,leftTri] using rows.abd

theorem at3456 (g x y z w : K) (rows : FiveCuts g 3 4 5 6 x y z w) :
    projection g 3 4 5 6=0 := by
  apply projection_zero g 3 4 5 6 x y z w
  · simpa only [covariance,mask0_0,mask3_5,mask3_0,mask0_5,bil] using rows.ac
  · simpa only [covariance,mask0_0,mask3_6,mask3_0,mask0_6,bil] using rows.ad
  · simpa only [covariance,mask0_0,mask4_6,mask4_0,mask0_6,bil] using rows.bd
  · simpa only [covariance,mask0_0,mask3_56,mask3_0,mask0_56,rightTri] using rows.acd
  · simpa only [covariance,mask0_0,mask34_6,mask34_0,mask0_6,leftTri] using rows.abd

end RKResearch.Certified.Graded.IntegralWord
