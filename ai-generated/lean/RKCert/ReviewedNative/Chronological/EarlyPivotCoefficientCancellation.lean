module

public import RKCert.ReviewedNative.GradedColumns
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

public section

/-! # Early-pivot cancellation from two regular coefficients -/

namespace RKResearch.Certified.Graded.Chronological

open Matrix

variable {K I J η β : Type*} [Field K] [Fintype I] [Fintype J]
  [Fintype β] [DecidableEq β]

/-- If the actual primitive and clock equations give their constant
and first regular coefficients, the early correction vanishes whenever
the coupling detects the pivot-zero primitive head and the deleted pivot's
constant coefficient is nonzero. This uses only two coefficients;
no arbitrary-grade clock prohibition is needed for this cancellation. -/
theorem early_pivot_cancel_of_regular_coefficients
    (Q D : Matrix η I K) (L C : Matrix J J K) (Cₐ : Matrix I I K) (A F : Matrix J I K)
    (G₀ G₁ : Matrix β β K) (H₀ H₁ : Matrix I β K) (K₀ K₁ : Matrix J β K)
    (p : I) (δ : J → K) (ℓ₀ ℓ₁ : β → K)
    (nil : L*L=0) (commute : L*C=C*L)
    (detect : Disjoint (D.mulVecLin.ker ⊓ (LinearMap.proj p : (I → K) →ₗ[K] K).ker)
      (L*A).mulVecLin.ker) (unit : IsUnit G₀)
    (kill : δ∈L.mulVecLin.ker) (livePivot : ℓ₀≠0)
    (zero₀ : H₀ p=0) (zero₁ : H₁ p=0)
    (head₀ : D*H₀=0) (head₁ : D*H₁=Q*H₀*G₀)
    (primitive₀ : L*K₀+A*H₀=0)
    (primitive₁ : L*K₁+A*H₁=(K₀-F*H₀)*G₀)
    (clock₀ : K₀*G₀-C*K₀=F*(H₀*G₀-Cₐ*H₀)+vecMulVec δ ℓ₀)
    (clock₁ : K₁*G₀+K₀*G₁-C*K₁=
      F*(H₁*G₀+H₀*G₁-Cₐ*H₁)+vecMulVec δ ℓ₁) :
    δ=0 := by
  classical
  have detects (H : Matrix I β K) (zero : H p=0) (hD : D*H=0) (hLA : (L*A)*H=0) : H=0 := by
    ext i j
    let v := fun i => H i j
    have d : D.mulVecLin v=0 := by
      funext k
      exact congrArg (fun M : Matrix η β K => M k j) hD
    have la : (L*A).mulVecLin v=0 := by
      funext k
      exact congrArg (fun M : Matrix J β K => M k j) hLA
    have vp : v∈(LinearMap.proj p : (I → K) →ₗ[K] K).ker :=
      LinearMap.mem_ker.mpr (congrFun zero j)
    exact congrFun ((Submodule.disjoint_def.mp detect) v
      ⟨LinearMap.mem_ker.mpr d,vp⟩ (LinearMap.mem_ker.mpr la)) i
  have lower₀ : (L*A)*H₀=0 := by
    simpa only [Matrix.mul_add,← Matrix.mul_assoc,nil,Matrix.zero_mul,zero_add,Matrix.mul_zero]
      using congrArg (fun M : Matrix J β K => L*M) primitive₀
  have zH₀ : H₀=0 := detects H₀ zero₀ head₀ lower₀
  have zK₀ : L*K₀=0 := by
    simpa only [zH₀,Matrix.mul_zero,add_zero] using primitive₀
  have lower₁ : (L*A)*H₁=0 := by
    simpa only [zH₀,Matrix.mul_zero,sub_zero,Matrix.mul_add,← Matrix.mul_assoc,nil,
      Matrix.zero_mul,zero_add,zK₀] using congrArg (fun M : Matrix J β K => L*M) primitive₁
  have zH₁ : H₁=0 := detects H₁ zero₁
    (by simpa only [zH₀,Matrix.mul_zero,Matrix.zero_mul] using head₁) lower₁
  have image : L*K₁=K₀*G₀ := by
    simpa only [zH₀,zH₁,Matrix.mul_zero,sub_zero,add_zero] using primitive₁
  have killMat : L*vecMulVec δ ℓ₁=0 := by
    rw [Matrix.mul_vecMulVec,← Matrix.mulVecLin_apply,LinearMap.mem_ker.mp kill,Matrix.zero_vecMulVec]
  have reduced : (L*K₁)*G₀-C*(L*K₁)=0 := by
    simpa only [Matrix.mul_sub,Matrix.mul_add,← Matrix.mul_assoc,zH₀,zH₁,zK₀,commute,
      Matrix.zero_mul,Matrix.mul_zero,zero_add,add_zero,sub_zero,killMat]
      using congrArg (fun M : Matrix J β K => L*M) clock₁
  have term : (K₀*G₀)*G₀=(C*K₀)*G₀ := by
    calc
      _ = C*(K₀*G₀) := by simpa only [image] using sub_eq_zero.mp reduced
      _ = _ := (Matrix.mul_assoc C K₀ G₀).symm
  have det : IsUnit G₀.det := (Matrix.isUnit_iff_isUnit_det G₀).mp unit
  have same : K₀*G₀=C*K₀ := by
    simpa only [Matrix.mul_nonsing_inv_cancel_right G₀ _ det] using
      congrArg (fun M : Matrix J β K => M*G₀⁻¹) term
  have zouter : vecMulVec δ ℓ₀=(0 : Matrix J β K) := by
    simpa only [zH₀,Matrix.zero_mul,Matrix.mul_zero,sub_zero,zero_add,same,sub_self]
      using clock₀.symm
  obtain ⟨j,nz⟩ : ∃ j, ℓ₀ j≠0 := by
    by_contra! all
    exact livePivot (funext all)
  funext i
  have e := congrArg (fun M : Matrix J β K => M i j) zouter
  rw [Matrix.vecMulVec_apply,Matrix.zero_apply] at e
  exact (mul_eq_zero.mp e).resolve_right nz

end RKResearch.Certified.Graded.Chronological
