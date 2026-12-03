module

public import RKCert.ReviewedNative.SDIRK8NinthLocalEntries
public import RKCert.ReviewedNative.SDIRK8CutTensorMaterialA
public import RKCert.ReviewedNative.SDIRK8CutTensorMaterialB
public import RKCert.ReviewedNative.SDIRK8CutTensorMaterialC
public import RKCert.ReviewedNative.SDIRK8PhysicalMarkMasks

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.LocalRead
open SmallProjectiveCubicCut IntegerPolyRootReplay PackedCuts ShiftedWords GradedPathHeight

theorem bridgee2p4 {K : Type*} [Field K] [CharZero K] (g : K) (c : ℕ→K) (h : scheduled g c e2p4) : genuine g c e2p4 := by
  have co : onBi (fun p:ZP=>eval p g) s1234.bd=matrixBi (bil g 2 4) := by
    have e:=congrArg Sheet.bd (eval_leaves g 1 2 3 4)
    rw [material1234] at e
    exact e
  change (onTri (fun p:ZP=>eval p g) (padded s1234.bd)).eval ⟨c 2,1⟩ ⟨c 4,1⟩ ⟨0,1⟩=0
  change (1:K)*(onBi (fun p:ZP=>eval p g) s1234.bd).eval ⟨c 2,1⟩ ⟨c 4,1⟩+(0:K)*_=0
  rw [one_mul,zero_mul,add_zero,co,← (bil_hom g 2 4).coefficients]
  change covariance 7 g [(2,c 2)] [(4,c 4)]=0 at h
  simpa only [covariance,mask0_0,mask2_4,mask2_0,mask0_4,bil] using h

theorem bridgee2p45 {K : Type*} [Field K] [CharZero K] (g : K) (c : ℕ→K) (h : scheduled g c e2p45) : genuine g c e2p45 := by
  have co : onTri (fun p:ZP=>eval p g) s2345.acd=tensor3 (rightTri g 2 4 5) := by
    have e:=congrArg Sheet.acd (eval_leaves g 2 3 4 5)
    rw [material2345] at e
    exact e
  change (onTri (fun p:ZP=>eval p g) (s2345.acd)).eval ⟨c 2,1⟩ ⟨c 4,1⟩ ⟨c 5,1⟩=0
  rw [co,(rightTri_hom g 2 4 5).tensor_eval]
  change covariance 7 g [(2,c 2)] [(4,c 4),(5,c 5)]=0 at h
  simpa only [covariance,mask0_0,mask2_45,mask2_0,mask0_45,rightTri] using h

theorem bridgee2p46 {K : Type*} [Field K] [CharZero K] (g : K) (c : ℕ→K) (h : scheduled g c e2p46) : genuine g c e2p46 := by
  have co : onTri (fun p:ZP=>eval p g) s2346.acd=tensor3 (rightTri g 2 4 6) := by
    have e:=congrArg Sheet.acd (eval_leaves g 2 3 4 6)
    rw [material2346] at e
    exact e
  change (onTri (fun p:ZP=>eval p g) (s2346.acd)).eval ⟨c 2,1⟩ ⟨c 4,1⟩ ⟨c 6,1⟩=0
  rw [co,(rightTri_hom g 2 4 6).tensor_eval]
  change covariance 7 g [(2,c 2)] [(4,c 4),(6,c 6)]=0 at h
  simpa only [covariance,mask0_0,mask2_46,mask2_0,mask0_46,rightTri] using h

theorem bridgee2p5 {K : Type*} [Field K] [CharZero K] (g : K) (c : ℕ→K) (h : scheduled g c e2p5) : genuine g c e2p5 := by
  have co : onBi (fun p:ZP=>eval p g) s1235.bd=matrixBi (bil g 2 5) := by
    have e:=congrArg Sheet.bd (eval_leaves g 1 2 3 5)
    rw [material1235] at e
    exact e
  change (onTri (fun p:ZP=>eval p g) (padded s1235.bd)).eval ⟨c 2,1⟩ ⟨c 5,1⟩ ⟨0,1⟩=0
  change (1:K)*(onBi (fun p:ZP=>eval p g) s1235.bd).eval ⟨c 2,1⟩ ⟨c 5,1⟩+(0:K)*_=0
  rw [one_mul,zero_mul,add_zero,co,← (bil_hom g 2 5).coefficients]
  change covariance 7 g [(2,c 2)] [(5,c 5)]=0 at h
  simpa only [covariance,mask0_0,mask2_5,mask2_0,mask0_5,bil] using h

theorem bridgee2p56 {K : Type*} [Field K] [CharZero K] (g : K) (c : ℕ→K) (h : scheduled g c e2p56) : genuine g c e2p56 := by
  have co : onTri (fun p:ZP=>eval p g) s2356.acd=tensor3 (rightTri g 2 5 6) := by
    have e:=congrArg Sheet.acd (eval_leaves g 2 3 5 6)
    rw [material2356] at e
    exact e
  change (onTri (fun p:ZP=>eval p g) (s2356.acd)).eval ⟨c 2,1⟩ ⟨c 5,1⟩ ⟨c 6,1⟩=0
  rw [co,(rightTri_hom g 2 5 6).tensor_eval]
  change covariance 7 g [(2,c 2)] [(5,c 5),(6,c 6)]=0 at h
  simpa only [covariance,mask0_0,mask2_56,mask2_0,mask0_56,rightTri] using h

theorem bridgee2p6 {K : Type*} [Field K] [CharZero K] (g : K) (c : ℕ→K) (h : scheduled g c e2p6) : genuine g c e2p6 := by
  have co : onBi (fun p:ZP=>eval p g) s1236.bd=matrixBi (bil g 2 6) := by
    have e:=congrArg Sheet.bd (eval_leaves g 1 2 3 6)
    rw [material1236] at e
    exact e
  change (onTri (fun p:ZP=>eval p g) (padded s1236.bd)).eval ⟨c 2,1⟩ ⟨c 6,1⟩ ⟨0,1⟩=0
  change (1:K)*(onBi (fun p:ZP=>eval p g) s1236.bd).eval ⟨c 2,1⟩ ⟨c 6,1⟩+(0:K)*_=0
  rw [one_mul,zero_mul,add_zero,co,← (bil_hom g 2 6).coefficients]
  change covariance 7 g [(2,c 2)] [(6,c 6)]=0 at h
  simpa only [covariance,mask0_0,mask2_6,mask2_0,mask0_6,bil] using h

theorem bridgee23p5 {K : Type*} [Field K] [CharZero K] (g : K) (c : ℕ→K) (h : scheduled g c e23p5) : genuine g c e23p5 := by
  have co : onTri (fun p:ZP=>eval p g) s2345.abd=tensor3 (leftTri g 2 3 5) := by
    have e:=congrArg Sheet.abd (eval_leaves g 2 3 4 5)
    rw [material2345] at e
    exact e
  change (onTri (fun p:ZP=>eval p g) (s2345.abd)).eval ⟨c 2,1⟩ ⟨c 3,1⟩ ⟨c 5,1⟩=0
  rw [co,(leftTri_hom g 2 3 5).tensor_eval]
  change covariance 7 g [(2,c 2),(3,c 3)] [(5,c 5)]=0 at h
  simpa only [covariance,mask0_0,mask23_5,mask23_0,mask0_5,leftTri] using h

theorem bridgee23p6 {K : Type*} [Field K] [CharZero K] (g : K) (c : ℕ→K) (h : scheduled g c e23p6) : genuine g c e23p6 := by
  have co : onTri (fun p:ZP=>eval p g) s2346.abd=tensor3 (leftTri g 2 3 6) := by
    have e:=congrArg Sheet.abd (eval_leaves g 2 3 4 6)
    rw [material2346] at e
    exact e
  change (onTri (fun p:ZP=>eval p g) (s2346.abd)).eval ⟨c 2,1⟩ ⟨c 3,1⟩ ⟨c 6,1⟩=0
  rw [co,(leftTri_hom g 2 3 6).tensor_eval]
  change covariance 7 g [(2,c 2),(3,c 3)] [(6,c 6)]=0 at h
  simpa only [covariance,mask0_0,mask23_6,mask23_0,mask0_6,leftTri] using h

end RKResearch.Certified.Graded.IntegralWord.LocalRead
