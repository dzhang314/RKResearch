module

public import RKCert.ReviewedNative.ComplementarySchurBands

public section

/-! # Cut compatibility of the actual Schur factors -/

namespace RKResearch.Certified.Graded

open Matrix

/-- The inverse of an invertible lower triangular matrix is
lower triangular in the same physical order. -/
theorem lower_triangular_inverse_of_unit_det
    {K I : Type*} [Field K] [Fintype I] [LinearOrder I] [DecidableEq I]
    (A : Matrix I I K) (lower : A.IsLowerTriangular) (det : IsUnit A.det) :
    A⁻¹.IsLowerTriangular := by
  let _ := A.invertibleOfIsUnitDet det
  exact Matrix.blockTriangular_inv_of_blockTriangular lower

/-- A convex principal block has the restricted inverse, since
the same cut preserves the lower triangular matrix products. -/
theorem lower_triangular_inverse_toBlock_of_interval
    {K I : Type*} [Field K] [Fintype I] [LinearOrder I] [DecidableEq I]
    (A : Matrix I I K) (lower : A.IsLowerTriangular) (det : IsUnit A.det)
    (p : I → Prop) [DecidablePred p]
    (interval : ∀ {i j k : I}, p i → p j → i≤k → k≤j → p k) :
    (A⁻¹).toBlock p p=(A.toBlock p p)⁻¹ := by
  apply Eq.symm
  apply Matrix.inv_eq_left_inv
  rw [← lower_triangular_mul_toBlock_of_interval _ _ (lower_triangular_inverse_of_unit_det A lower det)
    lower p interval,Matrix.nonsing_inv_mul A det,Matrix.toBlock_one_self]

private theorem ordered_tail_product_strict
    {K I Z J : Type*} [Field K] [Fintype I] [LinearOrder I] [LinearOrder J]
    (u : I ↪o J) (v : Z → J) (M : Matrix I I K) (R : Matrix I Z K)
    (lower : M.IsLowerTriangular) (strict : ∀ i j, u i≤v j → R i j=0) :
    ∀ i j, u i≤v j → (M*R) i j=0 := by
  intro i j ij
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases kj : u k≤v j
  · rw [strict _ _ kj,mul_zero]
  · have ik : i<k := u.lt_iff_lt.mp (ij.trans_lt (lt_of_not_ge kj))
    rw [lower ik,zero_mul]

/-- The two concrete Schur factors, not only the ordinary Schur
complement, restrict compatibly to every convex physical interval.
The original implicit/zero index orders are unchanged. -/
theorem filtered_schur_factors_toBlock_of_interval
    {K I Z J : Type*} [Field K] [Fintype I] [Fintype Z]
    [LinearOrder I] [LinearOrder J] [DecidableEq I] [DecidableEq Z]
    (u : I ↪o J) (v : Z → J)
    (D : Matrix I I K) (E : Matrix Z I K) (F : Matrix I Z K) (B : Matrix Z Z K)
    (lower : D.IsLowerTriangular) (det : IsUnit D.det)
    (he : ∀ i j, v i≤u j → E i j=0) (hf : ∀ i j, u i≤v j → F i j=0)
    (p : J → Prop) [DecidablePred p]
    (interval : ∀ {i j k : J}, p i → p j → i≤k → k≤j → p k) :
    let pi := p ∘ u
    let pz := p ∘ v
    let D' := D.toBlock pi pi
    let E' := E.toBlock pz pi
    let F' := F.toBlock pi pz
    let B' := B.toBlock pz pz
    (B-E*D⁻¹*F).toBlock pz pz=B'-E'*(D')⁻¹*F' ∧
      (1+E*D⁻¹*D⁻¹*F).toBlock pz pz=1+E'*(D')⁻¹*(D')⁻¹*F' := by
  intro pi pz D' E' F' B'
  let C := D⁻¹
  have diLower : C.IsLowerTriangular := lower_triangular_inverse_of_unit_det D lower det
  have dInv : C.toBlock pi pi=(D')⁻¹ :=
    lower_triangular_inverse_toBlock_of_interval D lower det pi
      (fun hi hj ik kj => interval hi hj (u.monotone ik) (u.monotone kj))
  have st₁ := ordered_tail_product_strict u v C F diLower hf
  have st₂ := ordered_tail_product_strict u v C (C*F) diLower st₁
  have tail (R : Matrix I Z K) (st : ∀ i j, u i≤v j → R i j=0) :
      (C*R).toBlock pi pz=(D')⁻¹*R.toBlock pi pz := by
    have mul := ordered_rectangular_mul_toBlock_of_interval C R u u v
      (fun _ _ h => diLower (u.lt_iff_lt.mp h)) (fun i j h => st i j h.le) p interval
    change (C*R).toBlock pi pz=C.toBlock pi pi*R.toBlock pi pz at mul
    rwa [dInv] at mul
  have fill (R : Matrix I Z K) (st : ∀ i j, u i≤v j → R i j=0) :
      (E*R).toBlock pz pz=E'*R.toBlock pi pz :=
    ordered_rectangular_mul_toBlock_of_interval E R v u v
      (fun i j h => he i j h.le) (fun i j h => st i j h.le) p interval
  have prod₁ : (E*C*F).toBlock pz pz=E'*(D')⁻¹*F' := by
    rw [Matrix.mul_assoc,fill _ st₁,tail F hf,← Matrix.mul_assoc]
  have prod₂ : (E*C*C*F).toBlock pz pz=E'*(D')⁻¹*(D')⁻¹*F' := by
    rw [Matrix.mul_assoc,Matrix.mul_assoc,fill _ st₂,tail (C*F) st₁,tail F hf]
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc]
  constructor
  · change B'-(E*C*F).toBlock pz pz=_
    rw [prod₁]
  · change (1 : Matrix Z Z K).toBlock pz pz+(E*C*C*F).toBlock pz pz=_
    rw [Matrix.toBlock_one_self,prod₂]

end RKResearch.Certified.Graded
