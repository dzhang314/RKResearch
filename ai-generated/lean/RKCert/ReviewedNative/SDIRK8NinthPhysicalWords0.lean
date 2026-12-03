module

public import RKCert.ReviewedNative.SDIRK8NinthLocalEntries
public import RKCert.ReviewedNative.SDIRK8CutTensorMaterialA
public import RKCert.ReviewedNative.SDIRK8CutTensorMaterialB
public import RKCert.ReviewedNative.SDIRK8CutTensorMaterialC
public import RKCert.ReviewedNative.SDIRK8PhysicalMarkMasks

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.LocalRead
open SmallProjectiveCubicCut IntegerPolyRootReplay PackedCuts ShiftedWords GradedPathHeight

theorem bridgee1p3 {K : Type*} [Field K] [CharZero K] (g : K) (c : ℕ→K) (h : scheduled g c e1p3) : genuine g c e1p3 := by
  have co : onBi (fun p:ZP=>eval p g) s1234.ac=matrixBi (bil g 1 3) := by
    have e:=congrArg Sheet.ac (eval_leaves g 1 2 3 4)
    rw [material1234] at e
    exact e
  change (onTri (fun p:ZP=>eval p g) (padded s1234.ac)).eval ⟨c 1,1⟩ ⟨c 3,1⟩ ⟨0,1⟩=0
  change (1:K)*(onBi (fun p:ZP=>eval p g) s1234.ac).eval ⟨c 1,1⟩ ⟨c 3,1⟩+(0:K)*_=0
  rw [one_mul,zero_mul,add_zero,co,← (bil_hom g 1 3).coefficients]
  change covariance 7 g [(1,c 1)] [(3,c 3)]=0 at h
  simpa only [covariance,mask0_0,mask1_3,mask1_0,mask0_3,bil] using h

theorem bridgee1p34 {K : Type*} [Field K] [CharZero K] (g : K) (c : ℕ→K) (h : scheduled g c e1p34) : genuine g c e1p34 := by
  have co : onTri (fun p:ZP=>eval p g) s1234.acd=tensor3 (rightTri g 1 3 4) := by
    have e:=congrArg Sheet.acd (eval_leaves g 1 2 3 4)
    rw [material1234] at e
    exact e
  change (onTri (fun p:ZP=>eval p g) (s1234.acd)).eval ⟨c 1,1⟩ ⟨c 3,1⟩ ⟨c 4,1⟩=0
  rw [co,(rightTri_hom g 1 3 4).tensor_eval]
  change covariance 7 g [(1,c 1)] [(3,c 3),(4,c 4)]=0 at h
  simpa only [covariance,mask0_0,mask1_34,mask1_0,mask0_34,rightTri] using h

theorem bridgee1p35 {K : Type*} [Field K] [CharZero K] (g : K) (c : ℕ→K) (h : scheduled g c e1p35) : genuine g c e1p35 := by
  have co : onTri (fun p:ZP=>eval p g) s1235.acd=tensor3 (rightTri g 1 3 5) := by
    have e:=congrArg Sheet.acd (eval_leaves g 1 2 3 5)
    rw [material1235] at e
    exact e
  change (onTri (fun p:ZP=>eval p g) (s1235.acd)).eval ⟨c 1,1⟩ ⟨c 3,1⟩ ⟨c 5,1⟩=0
  rw [co,(rightTri_hom g 1 3 5).tensor_eval]
  change covariance 7 g [(1,c 1)] [(3,c 3),(5,c 5)]=0 at h
  simpa only [covariance,mask0_0,mask1_35,mask1_0,mask0_35,rightTri] using h

theorem bridgee1p36 {K : Type*} [Field K] [CharZero K] (g : K) (c : ℕ→K) (h : scheduled g c e1p36) : genuine g c e1p36 := by
  have co : onTri (fun p:ZP=>eval p g) s1236.acd=tensor3 (rightTri g 1 3 6) := by
    have e:=congrArg Sheet.acd (eval_leaves g 1 2 3 6)
    rw [material1236] at e
    exact e
  change (onTri (fun p:ZP=>eval p g) (s1236.acd)).eval ⟨c 1,1⟩ ⟨c 3,1⟩ ⟨c 6,1⟩=0
  rw [co,(rightTri_hom g 1 3 6).tensor_eval]
  change covariance 7 g [(1,c 1)] [(3,c 3),(6,c 6)]=0 at h
  simpa only [covariance,mask0_0,mask1_36,mask1_0,mask0_36,rightTri] using h

theorem bridgee1p4 {K : Type*} [Field K] [CharZero K] (g : K) (c : ℕ→K) (h : scheduled g c e1p4) : genuine g c e1p4 := by
  have co : onBi (fun p:ZP=>eval p g) s1234.ad=matrixBi (bil g 1 4) := by
    have e:=congrArg Sheet.ad (eval_leaves g 1 2 3 4)
    rw [material1234] at e
    exact e
  change (onTri (fun p:ZP=>eval p g) (padded s1234.ad)).eval ⟨c 1,1⟩ ⟨c 4,1⟩ ⟨0,1⟩=0
  change (1:K)*(onBi (fun p:ZP=>eval p g) s1234.ad).eval ⟨c 1,1⟩ ⟨c 4,1⟩+(0:K)*_=0
  rw [one_mul,zero_mul,add_zero,co,← (bil_hom g 1 4).coefficients]
  change covariance 7 g [(1,c 1)] [(4,c 4)]=0 at h
  simpa only [covariance,mask0_0,mask1_4,mask1_0,mask0_4,bil] using h

theorem bridgee1p45 {K : Type*} [Field K] [CharZero K] (g : K) (c : ℕ→K) (h : scheduled g c e1p45) : genuine g c e1p45 := by
  have co : onTri (fun p:ZP=>eval p g) s1245.acd=tensor3 (rightTri g 1 4 5) := by
    have e:=congrArg Sheet.acd (eval_leaves g 1 2 4 5)
    rw [material1245] at e
    exact e
  change (onTri (fun p:ZP=>eval p g) (s1245.acd)).eval ⟨c 1,1⟩ ⟨c 4,1⟩ ⟨c 5,1⟩=0
  rw [co,(rightTri_hom g 1 4 5).tensor_eval]
  change covariance 7 g [(1,c 1)] [(4,c 4),(5,c 5)]=0 at h
  simpa only [covariance,mask0_0,mask1_45,mask1_0,mask0_45,rightTri] using h

theorem bridgee1p46 {K : Type*} [Field K] [CharZero K] (g : K) (c : ℕ→K) (h : scheduled g c e1p46) : genuine g c e1p46 := by
  have co : onTri (fun p:ZP=>eval p g) s1246.acd=tensor3 (rightTri g 1 4 6) := by
    have e:=congrArg Sheet.acd (eval_leaves g 1 2 4 6)
    rw [material1246] at e
    exact e
  change (onTri (fun p:ZP=>eval p g) (s1246.acd)).eval ⟨c 1,1⟩ ⟨c 4,1⟩ ⟨c 6,1⟩=0
  rw [co,(rightTri_hom g 1 4 6).tensor_eval]
  change covariance 7 g [(1,c 1)] [(4,c 4),(6,c 6)]=0 at h
  simpa only [covariance,mask0_0,mask1_46,mask1_0,mask0_46,rightTri] using h

theorem bridgee1p5 {K : Type*} [Field K] [CharZero K] (g : K) (c : ℕ→K) (h : scheduled g c e1p5) : genuine g c e1p5 := by
  have co : onBi (fun p:ZP=>eval p g) s1235.ad=matrixBi (bil g 1 5) := by
    have e:=congrArg Sheet.ad (eval_leaves g 1 2 3 5)
    rw [material1235] at e
    exact e
  change (onTri (fun p:ZP=>eval p g) (padded s1235.ad)).eval ⟨c 1,1⟩ ⟨c 5,1⟩ ⟨0,1⟩=0
  change (1:K)*(onBi (fun p:ZP=>eval p g) s1235.ad).eval ⟨c 1,1⟩ ⟨c 5,1⟩+(0:K)*_=0
  rw [one_mul,zero_mul,add_zero,co,← (bil_hom g 1 5).coefficients]
  change covariance 7 g [(1,c 1)] [(5,c 5)]=0 at h
  simpa only [covariance,mask0_0,mask1_5,mask1_0,mask0_5,bil] using h

end RKResearch.Certified.Graded.IntegralWord.LocalRead
