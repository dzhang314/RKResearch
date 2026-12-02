module

public import RKCert.ReviewedNative.GradedIntegralCutProjection
public import RKCert.ReviewedNative.SDIRK8FiveCutRows
public import RKCert.ReviewedNative.SDIRK8PhysicalMarkMasks

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord
open ShiftedWords
variable {K : Type*} [Field K] [CharZero K]

theorem at1234 (g x y z w : K) (rows : FiveCuts g 1 2 3 4 x y z w) :
    projection g 1 2 3 4=0 := by
  apply projection_zero g 1 2 3 4 x y z w
  · simpa only [covariance,mask0_0,mask1_3,mask1_0,mask0_3,bil] using rows.ac
  · simpa only [covariance,mask0_0,mask1_4,mask1_0,mask0_4,bil] using rows.ad
  · simpa only [covariance,mask0_0,mask2_4,mask2_0,mask0_4,bil] using rows.bd
  · simpa only [covariance,mask0_0,mask1_34,mask1_0,mask0_34,rightTri] using rows.acd
  · simpa only [covariance,mask0_0,mask12_4,mask12_0,mask0_4,leftTri] using rows.abd

theorem at1235 (g x y z w : K) (rows : FiveCuts g 1 2 3 5 x y z w) :
    projection g 1 2 3 5=0 := by
  apply projection_zero g 1 2 3 5 x y z w
  · simpa only [covariance,mask0_0,mask1_3,mask1_0,mask0_3,bil] using rows.ac
  · simpa only [covariance,mask0_0,mask1_5,mask1_0,mask0_5,bil] using rows.ad
  · simpa only [covariance,mask0_0,mask2_5,mask2_0,mask0_5,bil] using rows.bd
  · simpa only [covariance,mask0_0,mask1_35,mask1_0,mask0_35,rightTri] using rows.acd
  · simpa only [covariance,mask0_0,mask12_5,mask12_0,mask0_5,leftTri] using rows.abd

theorem at1236 (g x y z w : K) (rows : FiveCuts g 1 2 3 6 x y z w) :
    projection g 1 2 3 6=0 := by
  apply projection_zero g 1 2 3 6 x y z w
  · simpa only [covariance,mask0_0,mask1_3,mask1_0,mask0_3,bil] using rows.ac
  · simpa only [covariance,mask0_0,mask1_6,mask1_0,mask0_6,bil] using rows.ad
  · simpa only [covariance,mask0_0,mask2_6,mask2_0,mask0_6,bil] using rows.bd
  · simpa only [covariance,mask0_0,mask1_36,mask1_0,mask0_36,rightTri] using rows.acd
  · simpa only [covariance,mask0_0,mask12_6,mask12_0,mask0_6,leftTri] using rows.abd

theorem at1245 (g x y z w : K) (rows : FiveCuts g 1 2 4 5 x y z w) :
    projection g 1 2 4 5=0 := by
  apply projection_zero g 1 2 4 5 x y z w
  · simpa only [covariance,mask0_0,mask1_4,mask1_0,mask0_4,bil] using rows.ac
  · simpa only [covariance,mask0_0,mask1_5,mask1_0,mask0_5,bil] using rows.ad
  · simpa only [covariance,mask0_0,mask2_5,mask2_0,mask0_5,bil] using rows.bd
  · simpa only [covariance,mask0_0,mask1_45,mask1_0,mask0_45,rightTri] using rows.acd
  · simpa only [covariance,mask0_0,mask12_5,mask12_0,mask0_5,leftTri] using rows.abd

theorem at1246 (g x y z w : K) (rows : FiveCuts g 1 2 4 6 x y z w) :
    projection g 1 2 4 6=0 := by
  apply projection_zero g 1 2 4 6 x y z w
  · simpa only [covariance,mask0_0,mask1_4,mask1_0,mask0_4,bil] using rows.ac
  · simpa only [covariance,mask0_0,mask1_6,mask1_0,mask0_6,bil] using rows.ad
  · simpa only [covariance,mask0_0,mask2_6,mask2_0,mask0_6,bil] using rows.bd
  · simpa only [covariance,mask0_0,mask1_46,mask1_0,mask0_46,rightTri] using rows.acd
  · simpa only [covariance,mask0_0,mask12_6,mask12_0,mask0_6,leftTri] using rows.abd

end RKResearch.Certified.Graded.IntegralWord
