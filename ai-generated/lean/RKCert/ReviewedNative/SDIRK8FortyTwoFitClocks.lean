module

public import RKCert.ReviewedNative.SDIRK8FortyTwoClock1
public import RKCert.ReviewedNative.SDIRK8FortyTwoClock3
public import RKCert.ReviewedNative.SDIRK8FortyTwoClock4
public import RKCert.ReviewedNative.GradedIntegralFirstClockCommonRoot
public import RKCert.ReviewedNative.SDIRK8FiveCutRows

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.FiveFortyTwo
open IntegerPolyRootReplay IntegerPolyRootReplay.Packing SmallProjectiveCubicCut FirstFeedCircuit PackedCuts ShiftedWords
open RKCert.Portable.SDIRK8DepthSevenRealDiagonals
variable {K : Type*} [Field K] [CharZero K]

theorem fit_clocks (g x y z w : K) (root : eval d42 g=0)
    (rows : FiveCuts g 1 2 3 4 x y z w) (feed : CubicReads.liveCubic g x=0) :
    (carrierScale:K)*x=eval (clockNum 1) g ∧
    (carrierScale:K)*z=eval (clockNum 3) g ∧ (carrierScale:K)*w=eval (clockNum 4) g := by
  have ac : bil g 1 3 ⟨x,1⟩ ⟨z,1⟩=0:= by
    simpa only [covariance,mask0_0,mask1_3,mask1_0,mask0_3,bil] using rows.ac
  have ad : bil g 1 4 ⟨x,1⟩ ⟨w,1⟩=0:= by
    simpa only [covariance,mask0_0,mask1_4,mask1_0,mask0_4,bil] using rows.ad
  have f : (firstCubic g 1 3 4).eval x=0:=by
    apply right_cubic_vanishes g 1 3 4 x z w ac ad
    simpa only [covariance,mask0_0,mask1_34,mask1_0,mask0_34,rightTri] using rows.acd
  have enc:=firstEncoded_spec g 1 2 3 4
  rw [material1234] at enc
  have px : (carrierScale:K)*x=eval (clockNum 1) g:=by
    apply fixed1 g x root
    apply pivot_zero
    · rw [enc];exact f
    · exact (jPoly_spec g x).trans feed
  have ee:=eval_leaves g 1 2 3 4
  rw [material1234] at ee
  have e3:=congrArg Sheet.ac ee
  have e4:=congrArg Sheet.ad ee
  change onBi (fun p=>eval p g) s1234.ac=matrixBi (bil g 1 3) at e3
  change onBi (fun p=>eval p g) s1234.ad=matrixBi (bil g 1 4) at e4
  refine ⟨px,fixed3 g z root ?_,fixed4 g w root ?_⟩
  · apply nextPivot_zero g x z _ _ _ px
    rw [e3]
    exact ((bil_hom g 1 3).coefficients _ _).symm.trans ac
  · apply nextPivot_zero g x w _ _ _ px
    rw [e4]
    exact ((bil_hom g 1 4).coefficients _ _).symm.trans ad

end RKResearch.Certified.Graded.IntegralWord.FiveFortyTwo
