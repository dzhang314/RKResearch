module

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section

namespace RKResearch.Certified.Graded.Chronological

open Module

variable {K S : Type*} {m n o : Type*}

/-- Factor a field matrix through the dimension of its column span. -/
theorem exists_rank_factorization [Field K] [Fintype m] [Fintype n]
    (B : Matrix m n K) :
    ∃ (L : Matrix m (Fin B.rank) K) (R : Matrix (Fin B.rank) n K), L * R = B := by
  classical
  let V := LinearMap.range B.mulVecLin
  let b : Basis (Fin B.rank) K V := Module.finBasis K V
  have mem (j : n) : B.col j ∈ V := by
    change B.col j ∈ LinearMap.range B.mulVecLin
    rw [Matrix.range_mulVecLin]
    exact Submodule.subset_span ⟨j, rfl⟩
  let col (j : n) : V := ⟨B.col j, mem j⟩
  refine ⟨Matrix.of fun i a => (b a : m → K) i,
    Matrix.of fun a j => b.repr (col j) a, ?_⟩
  ext i j
  have h := congrArg (fun v : V => (v : m → K) i) (b.sum_repr (col j))
  simpa only [Matrix.mul_apply, Matrix.of_apply, Submodule.coe_sum,
    Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul,
    col, Matrix.col_apply, mul_comm] using h

/-- Extension of scalars cannot increase the rank of a field matrix. The
target need not be a field, and this inequality does not need injectivity. -/
theorem rank_map_le_of_field [Field K] [CommSemiring S] [StrongRankCondition S] [Fintype m] [Fintype n]
    (f : K →+* S) (B : Matrix m n K) :
    (B.map f).rank ≤ B.rank := by
  obtain ⟨L, R, hB⟩ := exists_rank_factorization B
  calc
    (B.map f).rank = (L.map f * R.map f).rank := by rw [← Matrix.map_mul, hB]
    _ ≤ (L.map f).rank := Matrix.rank_mul_le_left _ _
    _ ≤ B.rank := by simpa using (Matrix.rank_le_card_width (L.map f))

/-- A nonsingular square product over the polynomial ring requires at least
as much rank in its underlying constant field matrix. -/
theorem card_le_rank_of_polynomial_product_det_ne_zero
    [Field K] [Fintype m] [Fintype n] [Fintype o] [DecidableEq o]
    (B : Matrix m n K) (U : Matrix o m (Polynomial K))
    (V : Matrix n o (Polynomial K))
    (hdet : (U * B.map (Polynomial.C : K →+* Polynomial K) * V).det ≠ 0) :
    Fintype.card o ≤ B.rank := by
  calc
    Fintype.card o = (U * B.map (Polynomial.C : K →+* Polynomial K) * V).rank :=
      (Matrix.rank_of_det_ne_zero hdet).symm
    _ ≤ (U * B.map (Polynomial.C : K →+* Polynomial K)).rank :=
      Matrix.rank_mul_le_left _ _
    _ ≤ (B.map (Polynomial.C : K →+* Polynomial K)).rank := Matrix.rank_mul_le_right _ _
    _ ≤ B.rank := rank_map_le_of_field _ _

end RKResearch.Certified.Graded.Chronological
