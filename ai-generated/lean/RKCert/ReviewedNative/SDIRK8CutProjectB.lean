module

public import RKCert.ReviewedNative.GradedIntegralCutProjection
public import RKCert.ReviewedNative.SDIRK8FiveCutRows
public import RKCert.ReviewedNative.SDIRK8PhysicalMarkMasks

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord
open ShiftedWords
variable {K : Type*} [Field K] [CharZero K]

theorem at1256 (g x y z w : K) (rows : FiveCuts g 1 2 5 6 x y z w) :
    projection g 1 2 5 6=0 := by
  apply projection_zero g 1 2 5 6 x y z w
  · simpa only [covariance,mask0_0,mask1_5,mask1_0,mask0_5,bil] using rows.ac
  · simpa only [covariance,mask0_0,mask1_6,mask1_0,mask0_6,bil] using rows.ad
  · simpa only [covariance,mask0_0,mask2_6,mask2_0,mask0_6,bil] using rows.bd
  · simpa only [covariance,mask0_0,mask1_56,mask1_0,mask0_56,rightTri] using rows.acd
  · simpa only [covariance,mask0_0,mask12_6,mask12_0,mask0_6,leftTri] using rows.abd

theorem at1345 (g x y z w : K) (rows : FiveCuts g 1 3 4 5 x y z w) :
    projection g 1 3 4 5=0 := by
  apply projection_zero g 1 3 4 5 x y z w
  · simpa only [covariance,mask0_0,mask1_4,mask1_0,mask0_4,bil] using rows.ac
  · simpa only [covariance,mask0_0,mask1_5,mask1_0,mask0_5,bil] using rows.ad
  · simpa only [covariance,mask0_0,mask3_5,mask3_0,mask0_5,bil] using rows.bd
  · simpa only [covariance,mask0_0,mask1_45,mask1_0,mask0_45,rightTri] using rows.acd
  · simpa only [covariance,mask0_0,mask13_5,mask13_0,mask0_5,leftTri] using rows.abd

theorem at1346 (g x y z w : K) (rows : FiveCuts g 1 3 4 6 x y z w) :
    projection g 1 3 4 6=0 := by
  apply projection_zero g 1 3 4 6 x y z w
  · simpa only [covariance,mask0_0,mask1_4,mask1_0,mask0_4,bil] using rows.ac
  · simpa only [covariance,mask0_0,mask1_6,mask1_0,mask0_6,bil] using rows.ad
  · simpa only [covariance,mask0_0,mask3_6,mask3_0,mask0_6,bil] using rows.bd
  · simpa only [covariance,mask0_0,mask1_46,mask1_0,mask0_46,rightTri] using rows.acd
  · simpa only [covariance,mask0_0,mask13_6,mask13_0,mask0_6,leftTri] using rows.abd

theorem at1356 (g x y z w : K) (rows : FiveCuts g 1 3 5 6 x y z w) :
    projection g 1 3 5 6=0 := by
  apply projection_zero g 1 3 5 6 x y z w
  · simpa only [covariance,mask0_0,mask1_5,mask1_0,mask0_5,bil] using rows.ac
  · simpa only [covariance,mask0_0,mask1_6,mask1_0,mask0_6,bil] using rows.ad
  · simpa only [covariance,mask0_0,mask3_6,mask3_0,mask0_6,bil] using rows.bd
  · simpa only [covariance,mask0_0,mask1_56,mask1_0,mask0_56,rightTri] using rows.acd
  · simpa only [covariance,mask0_0,mask13_6,mask13_0,mask0_6,leftTri] using rows.abd

theorem at1456 (g x y z w : K) (rows : FiveCuts g 1 4 5 6 x y z w) :
    projection g 1 4 5 6=0 := by
  apply projection_zero g 1 4 5 6 x y z w
  · simpa only [covariance,mask0_0,mask1_5,mask1_0,mask0_5,bil] using rows.ac
  · simpa only [covariance,mask0_0,mask1_6,mask1_0,mask0_6,bil] using rows.ad
  · simpa only [covariance,mask0_0,mask4_6,mask4_0,mask0_6,bil] using rows.bd
  · simpa only [covariance,mask0_0,mask1_56,mask1_0,mask0_56,rightTri] using rows.acd
  · simpa only [covariance,mask0_0,mask14_6,mask14_0,mask0_6,leftTri] using rows.abd

end RKResearch.Certified.Graded.IntegralWord
