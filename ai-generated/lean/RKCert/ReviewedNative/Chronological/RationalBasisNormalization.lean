module

public import RKCert.ReviewedNative.Chronological.RationalMinorSelection
public import Mathlib.FieldTheory.RatFunc.Degree
import Mathlib.Data.Finset.Max

public section

/-! # Rational column-basis normalization at infinity

A full-column matrix admits an invertible change of basis whose entries
have no pole at infinity and whose selected pivot rows are literally
the identity. The pivot is a nonzero maximal-growth full minor;
row Cramer's rule controls every entry of the normalized matrix. -/

namespace RKResearch.Certified.Graded.Chronological

open Matrix

variable {K ι κ : Type*} [Field K] [Fintype κ] [DecidableEq κ]

private theorem normalized_row_entry (A : Matrix ι κ (RatFunc K)) (r : κ → ι)
    (nz : (A.submatrix r id).det ≠ 0) (i : ι) (j : κ) :
    (A * (A.submatrix r id)⁻¹) i j =
      (A.submatrix (Function.update r j i) id).det / (A.submatrix r id).det := by
  let B := A.submatrix r id
  have h := congrFun (Matrix.det_smul_inv_vecMul_eq_cramer_transpose B (A i)
    (isUnit_iff_ne_zero.mpr nz)) j
  have update : B.updateRow j (A i) = A.submatrix (Function.update r j i) id := by
    ext a b
    by_cases eq : a = j <;>
      simp [B, Matrix.updateRow_apply, eq]
  change (A * B⁻¹) i j = (A.submatrix (Function.update r j i) id).det / B.det
  rw [Matrix.cramer_transpose_apply, update] at h
  have entry : B.det * (A * B⁻¹) i j = (A.submatrix (Function.update r j i) id).det := h
  exact (eq_div_iff nz).mpr ((mul_comm _ _).trans entry)

variable [Fintype ι]

/-- Normalize a full rational column basis by a full row minor.
The pivot rows become the identity, and every normalized entry is
regular at infinity (integer degree at most zero, including zero). -/
theorem exists_regular_rational_basis_at_infinity
    (A : Matrix ι κ (RatFunc K)) (full : Function.Injective A.mulVecLin) :
    ∃ (rows : κ ↪ ι) (C : Matrix κ κ (RatFunc K)), IsUnit C ∧
      (A * C).submatrix rows id = 1 ∧
      ∀ i j, RatFunc.intDegree ((A * C) i j) ≤ 0 := by
  classical
  let noneRows : Fin 0 ↪ ι := ⟨Fin.elim0, fun a => Fin.elim0 a⟩
  have emptyOnto : Function.Surjective (A.submatrix noneRows id).mulVecLin :=
    fun _ => ⟨0, funext fun i => Fin.elim0 i⟩
  obtain ⟨initial, _, initialNZ⟩ := exists_full_minor_retaining_onto_rows A noneRows emptyOnto full
  let valid : Finset (κ → ι) := Finset.univ.filter fun r => (A.submatrix r id).det ≠ 0
  have nonempty : valid.Nonempty := ⟨initial, by simpa [valid] using initialNZ⟩
  obtain ⟨r, hr, maximal⟩ :=
    Finset.exists_max_image valid (fun r => (A.submatrix r id).det.intDegree) nonempty
  let B := A.submatrix r id
  have nz : B.det ≠ 0 := (Finset.mem_filter.mp hr).2
  have unit : IsUnit B.det := isUnit_iff_ne_zero.mpr nz
  have inj : Function.Injective r := by
    intro a b eq
    by_contra ne
    exact nz (B.det_zero_of_row_eq ne (funext fun j => congrArg (fun i => A i j) eq))
  let rows : κ ↪ ι := ⟨r, inj⟩
  refine ⟨rows, B⁻¹, Matrix.isUnit_nonsing_inv_iff.mpr ((B.isUnit_iff_isUnit_det).mpr unit), ?_, ?_⟩
  · change B * B⁻¹ = 1
    exact B.mul_nonsing_inv unit
  · intro i j
    rw [normalized_row_entry A r nz]
    by_cases h : (A.submatrix (Function.update r j i) id).det = 0
    · simp [h]
    · rw [RatFunc.intDegree_div h nz]
      exact sub_nonpos.mpr (maximal _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))

end RKResearch.Certified.Graded.Chronological
