module

public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Dimension.OrzechProperty

public section

/-! # Full-column minor selection with constant rows retained

First extend the independent seed rows to a basis chosen from the
literal rows. Surjectivity of a constant seed survives scalar extension
by lifting its right inverse. No row operations on the selected minor
are necessary. -/

namespace RKResearch.Certified.Graded.Chronological

open Module Matrix Polynomial

variable {K α β γ : Type*} [Field K] [Fintype α] [Fintype β] [Fintype γ] [DecidableEq β]

/-- A full-column-rank matrix has a nonzero minor containing any seed
row set whose own row read is onto. -/
theorem exists_full_minor_retaining_onto_rows (A : Matrix α β K) (seed : γ ↪ α)
    (onto : Function.Surjective (A.submatrix seed id).mulVecLin)
    (full : Function.Injective A.mulVecLin) :
    ∃ rows : β ↪ α, (∀ j, ∃ i, rows i=seed j) ∧ (A.submatrix rows id).det ≠ 0 := by
  classical
  let B := A.submatrix seed id
  have rankB : B.rank = Fintype.card γ := by
    rw [Matrix.rank,LinearMap.range_eq_top.mpr onto,finrank_top,finrank_fintype_fun_eq_card]
  have basisB : LinearIndependent K (A.row ∘ seed) := by
    change LinearIndependent K B.row
    apply linearIndependent_iff_card_eq_finrank_span.mpr
    rw [Set.finrank,← Matrix.rank_eq_finrank_span_row,rankB]
  have init : LinearIndepOn K A.row (Set.range seed) :=
    (linearIndepOn_range_iff seed.injective _).mpr basisB
  let S := init.extend (Set.subset_univ _)
  have basisS : LinearIndependent K (A.row ∘ (Subtype.val : S → α)) :=
    init.linearIndepOn_extend (Set.subset_univ _)
  have spanS : Submodule.span K (Set.range (A.row ∘ (Subtype.val : S → α))) =
      Submodule.span K (Set.range A.row) := by
    rw [Set.range_comp,Subtype.range_val]
    simpa only [Set.image_univ] using init.span_image_extend_eq_span_image (Set.subset_univ _)
  have rankA : A.rank = Fintype.card β := by
    simpa only [Matrix.rank,finrank_fintype_fun_eq_card] using LinearMap.finrank_range_of_inj full
  have cardS : Fintype.card S = Fintype.card β := by
    have h := linearIndependent_iff_card_eq_finrank_span.mp basisS
    rwa [Set.finrank,spanS,← Matrix.rank_eq_finrank_span_row,rankA] at h
  let e : β ≃ S := Fintype.equivOfCardEq cardS.symm
  let rows : β ↪ α := e.toEmbedding.trans ⟨Subtype.val,Subtype.val_injective⟩
  refine ⟨rows,?_,?_⟩
  · intro j
    let i : S := ⟨seed j,init.subset_extend (Set.subset_univ _) ⟨j,rfl⟩⟩
    exact ⟨e.symm i,congrArg Subtype.val (e.apply_symm_apply i)⟩
  · have li : LinearIndependent K (A.submatrix rows id).row := basisS.comp e e.injective
    have unit := Matrix.vecMul_injective_iff_isUnit.mp (Matrix.vecMul_injective_iff.mpr li)
    exact ((Matrix.isUnit_iff_isUnit_det _).mp unit).ne_zero

private theorem onto_rows_base_change {F : Type*} [Field F] (σ : K →+* F)
    (A : Matrix γ β K) (onto : Function.Surjective A.mulVecLin) :
    Function.Surjective (A.map σ).mulVecLin := by
  classical
  obtain ⟨B,h⟩ := A.mulVecLin.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr onto)
  have eq : A * B.toMatrix' = 1 := by
    have h' := congrArg (LinearMap.toMatrix' : _ → Matrix γ γ K) h
    rw [LinearMap.toMatrix'_comp,LinearMap.toMatrix'_id] at h'
    change A.toLin'.toMatrix' * B.toMatrix' = 1 at h'
    rwa [LinearMap.toMatrix'_toLin'] at h'
  have e : A.map σ * B.toMatrix'.map σ = 1 := by
    rw [← Matrix.map_mul,eq,Matrix.map_one] <;> simp
  intro v
  refine ⟨(B.toMatrix'.map σ).mulVecLin v,?_⟩
  rw [Matrix.mulVecLin_apply,Matrix.mulVecLin_apply,Matrix.mulVec_mulVec,e,Matrix.one_mulVec]

/-- A full-column-rank rational polynomial matrix has a nonzero
polynomial minor retaining all prescribed constant rows, provided
their finite evaluation read is onto. -/
theorem exists_polynomial_minor_retaining_constant_rows (A : Matrix α β K[X]) (seed : γ ↪ α)
    (degree : ∀ i j, (A (seed i) j).natDegree≤0)
    (onto : Function.Surjective ((A.map (evalRingHom (0:K))).submatrix seed id).mulVecLin)
    (full : Function.Injective (A.map (algebraMap (Polynomial K) (RatFunc K))).mulVecLin) :
    ∃ rows : β ↪ α, (∀ j, ∃ i, rows i=seed j) ∧ (A.submatrix rows id).det≠0 := by
  classical
  let σ := algebraMap (Polynomial K) (RatFunc K)
  let C₀ := (A.map (evalRingHom (0:K))).submatrix seed id
  have cmp : (A.map σ).submatrix seed id = C₀.map (algebraMap K (RatFunc K)) := by
    ext i j
    change σ (A (seed i) j) = algebraMap K (RatFunc K) ((A (seed i) j).eval 0)
    rw [eq_C_of_natDegree_le_zero (degree i j),eval_C,C_eq_algebraMap]
    exact (IsScalarTower.algebraMap_apply K (Polynomial K) (RatFunc K) _).symm
  have read : Function.Surjective ((A.map σ).submatrix seed id).mulVecLin :=
    cmp ▸ onto_rows_base_change _ C₀ onto
  obtain ⟨rows,keep,nz⟩ := exists_full_minor_retaining_onto_rows (A.map σ) seed read full
  refine ⟨rows,keep,?_⟩
  intro z
  apply nz
  change ((A.submatrix rows id).map σ).det=0
  change ((σ.mapMatrix) (A.submatrix rows id)).det=0
  rw [← σ.map_det,z,map_zero]

end RKResearch.Certified.Graded.Chronological
