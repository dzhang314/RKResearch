module

public import RKCert.ReviewedNative.SDIRK8NinthLocalEntries
public import RKCert.ReviewedNative.SDIRK8CutTensorMaterialA
public import RKCert.ReviewedNative.SDIRK8CutTensorMaterialB
public import RKCert.ReviewedNative.SDIRK8CutTensorMaterialC
public import RKCert.ReviewedNative.SDIRK8PhysicalMarkMasks

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.LocalRead
open SmallProjectiveCubicCut IntegerPolyRootReplay PackedCuts ShiftedWords GradedPathHeight

theorem bridgee24p6 {K : Type*} [Field K] [CharZero K] (g : K) (c : ℕ→K) (h : scheduled g c e24p6) : genuine g c e24p6 := by
  have co : onTri (fun p:ZP=>eval p g) s2456.abd=tensor3 (leftTri g 2 4 6) := by
    have e:=congrArg Sheet.abd (eval_leaves g 2 4 5 6)
    rw [material2456] at e
    exact e
  change (onTri (fun p:ZP=>eval p g) (s2456.abd)).eval ⟨c 2,1⟩ ⟨c 4,1⟩ ⟨c 6,1⟩=0
  rw [co,(leftTri_hom g 2 4 6).tensor_eval]
  change covariance 7 g [(2,c 2),(4,c 4)] [(6,c 6)]=0 at h
  simpa only [covariance,mask0_0,mask24_6,mask24_0,mask0_6,leftTri] using h

theorem bridgee3p5 {K : Type*} [Field K] [CharZero K] (g : K) (c : ℕ→K) (h : scheduled g c e3p5) : genuine g c e3p5 := by
  have co : onBi (fun p:ZP=>eval p g) s1345.bd=matrixBi (bil g 3 5) := by
    have e:=congrArg Sheet.bd (eval_leaves g 1 3 4 5)
    rw [material1345] at e
    exact e
  change (onTri (fun p:ZP=>eval p g) (padded s1345.bd)).eval ⟨c 3,1⟩ ⟨c 5,1⟩ ⟨0,1⟩=0
  change (1:K)*(onBi (fun p:ZP=>eval p g) s1345.bd).eval ⟨c 3,1⟩ ⟨c 5,1⟩+(0:K)*_=0
  rw [one_mul,zero_mul,add_zero,co,← (bil_hom g 3 5).coefficients]
  change covariance 7 g [(3,c 3)] [(5,c 5)]=0 at h
  simpa only [covariance,mask0_0,mask3_5,mask3_0,mask0_5,bil] using h

theorem bridgee3p56 {K : Type*} [Field K] [CharZero K] (g : K) (c : ℕ→K) (h : scheduled g c e3p56) : genuine g c e3p56 := by
  have co : onTri (fun p:ZP=>eval p g) s3456.acd=tensor3 (rightTri g 3 5 6) := by
    have e:=congrArg Sheet.acd (eval_leaves g 3 4 5 6)
    rw [material3456] at e
    exact e
  change (onTri (fun p:ZP=>eval p g) (s3456.acd)).eval ⟨c 3,1⟩ ⟨c 5,1⟩ ⟨c 6,1⟩=0
  rw [co,(rightTri_hom g 3 5 6).tensor_eval]
  change covariance 7 g [(3,c 3)] [(5,c 5),(6,c 6)]=0 at h
  simpa only [covariance,mask0_0,mask3_56,mask3_0,mask0_56,rightTri] using h

theorem bridgee3p6 {K : Type*} [Field K] [CharZero K] (g : K) (c : ℕ→K) (h : scheduled g c e3p6) : genuine g c e3p6 := by
  have co : onBi (fun p:ZP=>eval p g) s1346.bd=matrixBi (bil g 3 6) := by
    have e:=congrArg Sheet.bd (eval_leaves g 1 3 4 6)
    rw [material1346] at e
    exact e
  change (onTri (fun p:ZP=>eval p g) (padded s1346.bd)).eval ⟨c 3,1⟩ ⟨c 6,1⟩ ⟨0,1⟩=0
  change (1:K)*(onBi (fun p:ZP=>eval p g) s1346.bd).eval ⟨c 3,1⟩ ⟨c 6,1⟩+(0:K)*_=0
  rw [one_mul,zero_mul,add_zero,co,← (bil_hom g 3 6).coefficients]
  change covariance 7 g [(3,c 3)] [(6,c 6)]=0 at h
  simpa only [covariance,mask0_0,mask3_6,mask3_0,mask0_6,bil] using h

theorem bridgee4p6 {K : Type*} [Field K] [CharZero K] (g : K) (c : ℕ→K) (h : scheduled g c e4p6) : genuine g c e4p6 := by
  have co : onBi (fun p:ZP=>eval p g) s1456.bd=matrixBi (bil g 4 6) := by
    have e:=congrArg Sheet.bd (eval_leaves g 1 4 5 6)
    rw [material1456] at e
    exact e
  change (onTri (fun p:ZP=>eval p g) (padded s1456.bd)).eval ⟨c 4,1⟩ ⟨c 6,1⟩ ⟨0,1⟩=0
  change (1:K)*(onBi (fun p:ZP=>eval p g) s1456.bd).eval ⟨c 4,1⟩ ⟨c 6,1⟩+(0:K)*_=0
  rw [one_mul,zero_mul,add_zero,co,← (bil_hom g 4 6).coefficients]
  change covariance 7 g [(4,c 4)] [(6,c 6)]=0 at h
  simpa only [covariance,mask0_0,mask4_6,mask4_0,mask0_6,bil] using h

end RKResearch.Certified.Graded.IntegralWord.LocalRead
