module

public import RKCert.ReviewedNative.SDIRK8NinthLocalEntries
public import RKCert.ReviewedNative.SDIRK8CutTensorMaterialA
public import RKCert.ReviewedNative.SDIRK8CutTensorMaterialB
public import RKCert.ReviewedNative.SDIRK8CutTensorMaterialC
public import RKCert.ReviewedNative.SDIRK8PhysicalMarkMasks

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.LocalRead
open SmallProjectiveCubicCut IntegerPolyRootReplay PackedCuts ShiftedWords GradedPathHeight

theorem bridgee1p56 {K : Type*} [Field K] [CharZero K] (g : K) (c : ℕ→K) (h : scheduled g c e1p56) : genuine g c e1p56 := by
  have co : onTri (fun p:ZP=>eval p g) s1256.acd=tensor3 (rightTri g 1 5 6) := by
    have e:=congrArg Sheet.acd (eval_leaves g 1 2 5 6)
    rw [material1256] at e
    exact e
  change (onTri (fun p:ZP=>eval p g) (s1256.acd)).eval ⟨c 1,1⟩ ⟨c 5,1⟩ ⟨c 6,1⟩=0
  rw [co,(rightTri_hom g 1 5 6).tensor_eval]
  change covariance 7 g [(1,c 1)] [(5,c 5),(6,c 6)]=0 at h
  simpa only [covariance,mask0_0,mask1_56,mask1_0,mask0_56,rightTri] using h

theorem bridgee1p6 {K : Type*} [Field K] [CharZero K] (g : K) (c : ℕ→K) (h : scheduled g c e1p6) : genuine g c e1p6 := by
  have co : onBi (fun p:ZP=>eval p g) s1236.ad=matrixBi (bil g 1 6) := by
    have e:=congrArg Sheet.ad (eval_leaves g 1 2 3 6)
    rw [material1236] at e
    exact e
  change (onTri (fun p:ZP=>eval p g) (padded s1236.ad)).eval ⟨c 1,1⟩ ⟨c 6,1⟩ ⟨0,1⟩=0
  change (1:K)*(onBi (fun p:ZP=>eval p g) s1236.ad).eval ⟨c 1,1⟩ ⟨c 6,1⟩+(0:K)*_=0
  rw [one_mul,zero_mul,add_zero,co,← (bil_hom g 1 6).coefficients]
  change covariance 7 g [(1,c 1)] [(6,c 6)]=0 at h
  simpa only [covariance,mask0_0,mask1_6,mask1_0,mask0_6,bil] using h

theorem bridgee12p4 {K : Type*} [Field K] [CharZero K] (g : K) (c : ℕ→K) (h : scheduled g c e12p4) : genuine g c e12p4 := by
  have co : onTri (fun p:ZP=>eval p g) s1234.abd=tensor3 (leftTri g 1 2 4) := by
    have e:=congrArg Sheet.abd (eval_leaves g 1 2 3 4)
    rw [material1234] at e
    exact e
  change (onTri (fun p:ZP=>eval p g) (s1234.abd)).eval ⟨c 1,1⟩ ⟨c 2,1⟩ ⟨c 4,1⟩=0
  rw [co,(leftTri_hom g 1 2 4).tensor_eval]
  change covariance 7 g [(1,c 1),(2,c 2)] [(4,c 4)]=0 at h
  simpa only [covariance,mask0_0,mask12_4,mask12_0,mask0_4,leftTri] using h

theorem bridgee12p5 {K : Type*} [Field K] [CharZero K] (g : K) (c : ℕ→K) (h : scheduled g c e12p5) : genuine g c e12p5 := by
  have co : onTri (fun p:ZP=>eval p g) s1235.abd=tensor3 (leftTri g 1 2 5) := by
    have e:=congrArg Sheet.abd (eval_leaves g 1 2 3 5)
    rw [material1235] at e
    exact e
  change (onTri (fun p:ZP=>eval p g) (s1235.abd)).eval ⟨c 1,1⟩ ⟨c 2,1⟩ ⟨c 5,1⟩=0
  rw [co,(leftTri_hom g 1 2 5).tensor_eval]
  change covariance 7 g [(1,c 1),(2,c 2)] [(5,c 5)]=0 at h
  simpa only [covariance,mask0_0,mask12_5,mask12_0,mask0_5,leftTri] using h

theorem bridgee12p6 {K : Type*} [Field K] [CharZero K] (g : K) (c : ℕ→K) (h : scheduled g c e12p6) : genuine g c e12p6 := by
  have co : onTri (fun p:ZP=>eval p g) s1236.abd=tensor3 (leftTri g 1 2 6) := by
    have e:=congrArg Sheet.abd (eval_leaves g 1 2 3 6)
    rw [material1236] at e
    exact e
  change (onTri (fun p:ZP=>eval p g) (s1236.abd)).eval ⟨c 1,1⟩ ⟨c 2,1⟩ ⟨c 6,1⟩=0
  rw [co,(leftTri_hom g 1 2 6).tensor_eval]
  change covariance 7 g [(1,c 1),(2,c 2)] [(6,c 6)]=0 at h
  simpa only [covariance,mask0_0,mask12_6,mask12_0,mask0_6,leftTri] using h

theorem bridgee13p5 {K : Type*} [Field K] [CharZero K] (g : K) (c : ℕ→K) (h : scheduled g c e13p5) : genuine g c e13p5 := by
  have co : onTri (fun p:ZP=>eval p g) s1345.abd=tensor3 (leftTri g 1 3 5) := by
    have e:=congrArg Sheet.abd (eval_leaves g 1 3 4 5)
    rw [material1345] at e
    exact e
  change (onTri (fun p:ZP=>eval p g) (s1345.abd)).eval ⟨c 1,1⟩ ⟨c 3,1⟩ ⟨c 5,1⟩=0
  rw [co,(leftTri_hom g 1 3 5).tensor_eval]
  change covariance 7 g [(1,c 1),(3,c 3)] [(5,c 5)]=0 at h
  simpa only [covariance,mask0_0,mask13_5,mask13_0,mask0_5,leftTri] using h

theorem bridgee13p6 {K : Type*} [Field K] [CharZero K] (g : K) (c : ℕ→K) (h : scheduled g c e13p6) : genuine g c e13p6 := by
  have co : onTri (fun p:ZP=>eval p g) s1346.abd=tensor3 (leftTri g 1 3 6) := by
    have e:=congrArg Sheet.abd (eval_leaves g 1 3 4 6)
    rw [material1346] at e
    exact e
  change (onTri (fun p:ZP=>eval p g) (s1346.abd)).eval ⟨c 1,1⟩ ⟨c 3,1⟩ ⟨c 6,1⟩=0
  rw [co,(leftTri_hom g 1 3 6).tensor_eval]
  change covariance 7 g [(1,c 1),(3,c 3)] [(6,c 6)]=0 at h
  simpa only [covariance,mask0_0,mask13_6,mask13_0,mask0_6,leftTri] using h

theorem bridgee14p6 {K : Type*} [Field K] [CharZero K] (g : K) (c : ℕ→K) (h : scheduled g c e14p6) : genuine g c e14p6 := by
  have co : onTri (fun p:ZP=>eval p g) s1456.abd=tensor3 (leftTri g 1 4 6) := by
    have e:=congrArg Sheet.abd (eval_leaves g 1 4 5 6)
    rw [material1456] at e
    exact e
  change (onTri (fun p:ZP=>eval p g) (s1456.abd)).eval ⟨c 1,1⟩ ⟨c 4,1⟩ ⟨c 6,1⟩=0
  rw [co,(leftTri_hom g 1 4 6).tensor_eval]
  change covariance 7 g [(1,c 1),(4,c 4)] [(6,c 6)]=0 at h
  simpa only [covariance,mask0_0,mask14_6,mask14_0,mask0_6,leftTri] using h

end RKResearch.Certified.Graded.IntegralWord.LocalRead
