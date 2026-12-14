module

public import AuditSDIRK8RearActionJoin
public import Mathlib.Data.Matrix.Mul

@[expose] public section

/-! How the actual stored completion produces its four paid rear columns.
Only its basis inverse is required; the fifth column of Q is irrelevant. -/
namespace RKResearch.Certified.SDIRK8ACWordWitness

open ConstructorInternal
open IntegerPolyRootReplay.RationalResidue
open scoped Matrix BigOperators

/-- Evaluate the stored residue entries, without evaluating matrix multiplication. -/
def evalMatrix {K : Type*} [Field K] (y : K) (m n : ℕ) (D : ResidueMatrix) :
    Matrix (Fin m) (Fin n) K := fun i j => qEval (matAt D i.val j.val) y

theorem eval_mm {K : Type*} [Field K] [CharZero K] {y : K}
    (root : IntegerPolyRootReplay.eval P y = 0) (m n k : ℕ) (L M : ResidueMatrix) :
    evalMatrix y m k (mm m n k L M) = evalMatrix y m n L * evalMatrix y n k M := by
  ext i j
  simp only [evalMatrix, mm, matAt_mat i.isLt j.isLt, eval_dot_sum root, Matrix.mul_apply]

theorem eval_tr {K : Type*} [Field K] (y : K) (m n : ℕ) (D : ResidueMatrix) :
    evalMatrix y n m (tr m n D) = (evalMatrix y m n D)ᵀ := by
  ext i j
  simp only [evalMatrix, tr, matAt_mat i.isLt j.isLt, Matrix.transpose_apply]

section Abstract
variable {I J K : Type*} [Fintype I] [DecidableEq I] [CommSemiring K]

omit [DecidableEq I] in
private theorem mul_cols (L R : Matrix I I K) (e : J → I) :
    L * R.submatrix id e = (L*R).submatrix id e := by
  ext i j
  rfl

/-- Prescribing the selected columns of Q prescribes the action on the
corresponding columns of the chosen basis. -/
theorem fit_columns_of_basis_inverse (U V Q : Matrix I I K) (Z : Matrix I J K) (e : J → I)
    (hVU : V*U = 1) (hUV : U*V = 1) (hQ : Q.submatrix id e = Uᵀ*Z) :
    (Vᵀ * (Q*V)) * U.submatrix id e = Z := by
  have hT : V * U.submatrix id e = (1 : Matrix I I K).submatrix id e := by
    rw [mul_cols, hVU]
  calc
    _ = Vᵀ * (Q * (V * U.submatrix id e)) := by simp only [Matrix.mul_assoc]
    _ = Vᵀ * (Q.submatrix id e) := by rw [hT, mul_cols, Matrix.mul_one]
    _ = Vᵀ * (Uᵀ * Z) := by rw [hQ]
    _ = Z := by rw [← Matrix.mul_assoc, ← Matrix.transpose_mul, hUV,
      Matrix.transpose_one, Matrix.one_mul]

end Abstract

private theorem basis_first_columns {K : Type*} [Field K] (y : K) :
    (evalMatrix y 5 5 selectedBasis).submatrix id (Fin.castSucc : Fin 4 → Fin 5) =
      (evalMatrix y 10 4 selectedInputs).submatrix (Fin.castAdd 5) id := by
  ext i j
  have hj : j.val < 5 := j.isLt.trans (by decide)
  simp only [evalMatrix, Matrix.submatrix_apply, id_eq, Fin.val_castSucc, Fin.val_castAdd,
    selectedBasis, matAt_mat i.isLt hj, ite_eq_left j.isLt]

private theorem corner_first_columns {K : Type*} [Field K] [CharZero K] {y : K}
    (root : IntegerPolyRootReplay.eval P y = 0) :
    (evalMatrix y 5 5 selectedCorner).submatrix id (Fin.castSucc : Fin 4 → Fin 5) =
      (evalMatrix y 5 5 selectedBasis)ᵀ * evalMatrix y 5 4 selectedGap := by
  let D := mm 5 5 4 (tr 5 5 selectedBasis) selectedGap
  have h : (evalMatrix y 5 5 selectedCorner).submatrix id (Fin.castSucc : Fin 4 → Fin 5) =
      evalMatrix y 5 4 D := by
    ext i j
    have hj : j.val < 5 := j.isLt.trans (by decide)
    simp only [evalMatrix, Matrix.submatrix_apply, id_eq, Fin.val_castSucc,
      selectedCorner, matAt_mat i.isLt hj, ite_eq_left j.isLt, D]
  rw [h]
  change evalMatrix y 5 4 (mm 5 5 4 (tr 5 5 selectedBasis) selectedGap) = _
  rw [eval_mm root, eval_tr]

/-- Exact fit premise of the rear action join on the actual observed arrays.
The two basis equalities are stated separately to avoid a determinant import;
over a field either follows from the other by finite square direct-finiteness. -/
theorem eval_middle_fit_of_basis_inverse {K : Type*} [Field K] [CharZero K] {y : K}
    (root : IntegerPolyRootReplay.eval P y = 0)
    (hu : evalMatrix y 5 5 selectedBasisInv * evalMatrix y 5 5 selectedBasis = 1)
    (hv : evalMatrix y 5 5 selectedBasis * evalMatrix y 5 5 selectedBasisInv = 1)
    (i : Fin 5) (k : Fin 4) :
    (∑ j : Fin 5, qEval (matAt selectedMiddle i.val j.val) y *
      qEval (matAt selectedInputs j.val k.val) y) = qEval (matAt selectedGap i.val k.val) y := by
  have hM : evalMatrix y 5 5 selectedMiddle =
      (evalMatrix y 5 5 selectedBasisInv)ᵀ *
        (evalMatrix y 5 5 selectedCorner * evalMatrix y 5 5 selectedBasisInv) := by
    simp only [selectedMiddle, eval_mm root, eval_tr]
  have hf : evalMatrix y 5 5 selectedMiddle *
      (evalMatrix y 10 4 selectedInputs).submatrix (Fin.castAdd 5) id =
        evalMatrix y 5 4 selectedGap := by
    rw [hM, ← basis_first_columns]
    exact fit_columns_of_basis_inverse _ _ _ _ Fin.castSucc hu hv (corner_first_columns root)
  simpa only [evalMatrix, Matrix.mul_apply, Matrix.submatrix_apply, id_eq, Fin.val_castAdd] using
    congrArg (fun M : Matrix (Fin 5) (Fin 4) K => M i k) hf

end RKResearch.Certified.SDIRK8ACWordWitness
