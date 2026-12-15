module

public import RKCert.ReviewedNative.Chronological.SampledMinor
import RKCert.ReviewedNative.Chronological.RationalMinorSelection
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Lean.Elab.Tactic.Omega

public section

/-! # A mixed affine leading matrix bounds generic nullity

Reverse the coefficients of variable rows only. Evaluating at zero
gives the mixed leading matrix; substituting the inverse parameter
gives row-scaled copies of the original matrix. Constant rows stay
literal in both operations. -/

namespace RKResearch.Certified.Graded.Chronological

open Module Matrix Polynomial

variable {K α β : Type*} [Field K] [Fintype α] [Fintype β]

private theorem exists_rank_minor (A : Matrix α β K) :
    ∃ (r : Fin A.rank ↪ α) (c : Fin A.rank ↪ β), (A.submatrix r c).det ≠ 0 := by
  classical
  have E := linearIndepOn_empty K A.col
  let S := E.extend (Set.empty_subset (Set.univ : Set β))
  have ind : LinearIndependent K (A.col ∘ (Subtype.val : S → β)) :=
    E.linearIndepOn_extend (Set.empty_subset _)
  have spanS : Submodule.span K (Set.range (A.col ∘ (Subtype.val : S → β))) =
      Submodule.span K (Set.range A.col) := by
    rw [Set.range_comp, Subtype.range_val]
    simpa only [Set.image_univ] using E.span_image_extend_eq_span_image (Set.empty_subset (Set.univ : Set β))
  have n : Fintype.card S = A.rank := by
    have h := linearIndependent_iff_card_eq_finrank_span.mp ind
    rwa [Set.finrank, spanS, ← Matrix.rank_eq_finrank_span_cols] at h
  let e : Fin A.rank ≃ S := Fintype.equivOfCardEq ((Fintype.card_fin _).trans n.symm)
  let c : Fin A.rank ↪ β := e.toEmbedding.trans ⟨Subtype.val, Subtype.val_injective⟩
  let B := A.submatrix id c
  have col : LinearIndependent K B.col := ind.comp e e.injective
  have full : Function.Injective B.mulVecLin := Matrix.mulVec_injective_iff.mpr col
  let seed : Fin 0 ↪ α := ⟨Fin.elim0, fun a _ _ => Fin.elim0 a⟩
  have onto : Function.Surjective (B.submatrix seed id).mulVecLin :=
    fun _ => ⟨0, Subsingleton.elim _ _⟩
  obtain ⟨r,_,hr⟩ := exists_full_minor_retaining_onto_rows B seed onto full
  exact ⟨r,c,hr⟩

private theorem rank_evaluation_le {F : Type*} [Field F] (A : Matrix α β K[X]) (a : K)
    (φ : K[X] →+* F) (inj : Function.Injective φ) :
    (A.map (evalRingHom a)).rank ≤ (A.map φ).rank := by
  classical
  let n := (A.map (evalRingHom a)).rank
  obtain ⟨r,c,nz⟩ := exists_rank_minor (A.map (evalRingHom a))
  let B := A.submatrix r c
  have pnz : B.det ≠ 0 := by
    intro z
    apply nz
    change ((evalRingHom a).mapMatrix B).det = 0
    rw [← (evalRingHom a).map_det, z, map_zero]
  have fnz : ((A.map φ).submatrix r c).det ≠ 0 := by
    change (φ.mapMatrix B).det ≠ 0
    rw [← φ.map_det]
    exact fun h => pnz (inj (h.trans (map_zero φ).symm))
  have eq : ((A.map φ).submatrix r c).rank = n :=
    (Matrix.rank_of_det_ne_zero fnz).trans (Fintype.card_fin _)
  change n ≤ _
  rw [← eq]
  exact (A.map φ).rank_submatrix_le r c

/-- Reverse the affine monomials in the specified rows; do not
homogenize or reverse any constant row. -/
noncomputable def reverseAffineRows [DecidableEq α] (A : Matrix α β K[X]) (R : Finset α) :
    Matrix α β K[X] :=
  Matrix.of fun i j => if i ∈ R then C ((A i j).coeff 1) + X * C ((A i j).coeff 0) else A i j

omit [Fintype α] [Fintype β] in
theorem reverseAffineRows_at_zero [DecidableEq α] (A : Matrix α β K[X]) (R : Finset α) :
    (reverseAffineRows A R).map (evalRingHom (0 : K)) = affineLeading A R := by
  ext i j
  by_cases hi : i ∈ R <;> simp [reverseAffineRows, affineLeading, hi, ← coeff_zero_eq_eval_zero]

omit [Fintype β] in
private theorem reverseAffineRows_at_inverse [DecidableEq α] (A : Matrix α β K[X]) (R : Finset α)
    (degree : ∀ i j, (A i j).natDegree ≤ if i ∈ R then 1 else 0) :
    (reverseAffineRows A R).map (aeval ((RatFunc.X : RatFunc K)⁻¹)).toRingHom =
      diagonal (fun i => if i ∈ R then (RatFunc.X : RatFunc K)⁻¹ else 1) *
        A.map (algebraMap (Polynomial K) (RatFunc K)) := by
  ext i j
  rw [Matrix.diagonal_mul]
  by_cases hi : i ∈ R
  · have da : (A i j).natDegree ≤ 1 := by simpa only [ite_eq_left hi] using degree i j
    have eq := eq_X_add_C_of_natDegree_le_one da
    simp only [Matrix.map_apply, reverseAffineRows, Matrix.of_apply, ite_eq_left hi]
    conv_rhs => rw [eq]
    change aeval ((RatFunc.X : RatFunc K)⁻¹)
        (C ((A i j).coeff 1) + X * C ((A i j).coeff 0)) = _
    simp only [map_add, map_mul, aeval_C, aeval_X, RatFunc.algebraMap_eq_C,
      RatFunc.algebraMap_C, RatFunc.algebraMap_X]
    rw [mul_add, mul_left_comm (RatFunc.X : RatFunc K)⁻¹,
      inv_mul_cancel₀ RatFunc.X_ne_zero, mul_one]
  · have da : (A i j).natDegree ≤ 0 := by simpa only [ite_eq_right hi] using degree i j
    simp only [Matrix.map_apply, reverseAffineRows, Matrix.of_apply, ite_eq_right hi, one_mul]
    rw [eq_C_of_natDegree_le_zero da]
    simp

/-- The mixed leading matrix at infinity cannot have larger rank
than the rational polynomial matrix. -/
theorem affineLeading_rank_le_rational [DecidableEq α]
    (A : Matrix α β K[X]) (R : Finset α)
    (degree : ∀ i j, (A i j).natDegree ≤ if i ∈ R then 1 else 0) :
    (affineLeading A R).rank ≤ (A.map (algebraMap (Polynomial K) (RatFunc K))).rank := by
  let z : RatFunc K := RatFunc.X
  have tr : Transcendental K z⁻¹ :=
    fun h => RatFunc.transcendental_X (IsAlgebraic.inv_iff.mp h)
  have rank := rank_evaluation_le (reverseAffineRows A R) 0 (aeval z⁻¹).toRingHom
    (transcendental_iff_injective.mp tr)
  rw [reverseAffineRows_at_zero, reverseAffineRows_at_inverse A R degree] at rank
  exact rank.trans (Matrix.rank_mul_le_right _ _)

/-- In particular the generic kernel dimension is at most the
nullity at mixed infinity, with constant rows counted unchanged. -/
theorem rational_nullity_le_affineLeading [DecidableEq α]
    (A : Matrix α β K[X]) (R : Finset α)
    (degree : ∀ i j, (A i j).natDegree ≤ if i ∈ R then 1 else 0) :
    finrank (RatFunc K) (A.map (algebraMap (Polynomial K) (RatFunc K))).mulVecLin.ker ≤
      finrank K (affineLeading A R).mulVecLin.ker := by
  have h := affineLeading_rank_le_rational A R degree
  have n := (A.map (algebraMap (Polynomial K) (RatFunc K))).mulVecLin.finrank_range_add_finrank_ker
  have m := (affineLeading A R).mulVecLin.finrank_range_add_finrank_ker
  rw [← Matrix.rank, finrank_fintype_fun_eq_card] at n m
  omega

end RKResearch.Certified.Graded.Chronological
