module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

/-! A square matrix with a single appended row and unit last column.
This is block multiplication on the actual Fin (n+1) stage type. -/
namespace RKResearch.Certified.LowerBorderMatrix

open scoped Matrix BigOperators

variable {n : ℕ} {R : Type*} [Semiring R]

def extend (A : Matrix (Fin n) (Fin n) R) (t : Fin n → R) :
    Matrix (Fin (n+1)) (Fin (n+1)) R :=
  fun i j => Fin.lastCases (Fin.lastCases 1 t j)
    (fun k => Fin.lastCases 0 (A k) j) i

@[simp] theorem ff (A : Matrix (Fin n) (Fin n) R) (t : Fin n → R) (i j : Fin n) :
    extend A t i.castSucc j.castSucc = A i j := by
  simp only [extend, Fin.lastCases_castSucc]

@[simp] theorem fl (A : Matrix (Fin n) (Fin n) R) (t : Fin n → R) (i : Fin n) :
    extend A t i.castSucc (Fin.last n) = 0 := by
  simp only [extend, Fin.lastCases_castSucc, Fin.lastCases_last]

@[simp] theorem lf (A : Matrix (Fin n) (Fin n) R) (t : Fin n → R) (j : Fin n) :
    extend A t (Fin.last n) j.castSucc = t j := by
  simp only [extend, Fin.lastCases_last, Fin.lastCases_castSucc]

@[simp] theorem ll (A : Matrix (Fin n) (Fin n) R) (t : Fin n → R) :
    extend A t (Fin.last n) (Fin.last n) = 1 := by
  simp only [extend, Fin.lastCases_last]

theorem extend_mul (D A : Matrix (Fin n) (Fin n) R) (w t : Fin n → R) :
    extend D w * extend A t = extend (D*A) (w ᵥ* A + t) := by
  ext i j
  refine Fin.lastCases ?_ (fun a => ?_) i
  · refine Fin.lastCases ?_ (fun b => ?_) j
    · simp [Matrix.mul_apply, Fin.sum_univ_castSucc]
    · simp [Matrix.mul_apply, Fin.sum_univ_castSucc, Matrix.vecMul_apply_eq_sum]
  · refine Fin.lastCases ?_ (fun b => ?_) j
    · simp [Matrix.mul_apply, Fin.sum_univ_castSucc]
    · simp [Matrix.mul_apply, Fin.sum_univ_castSucc]

theorem extend_one_zero :
    extend (1 : Matrix (Fin n) (Fin n) R) 0 = 1 := by
  ext i j
  refine Fin.lastCases ?_ (fun a => ?_) i
  · refine Fin.lastCases ?_ (fun b => ?_) j
    · simp only [ll, Matrix.one_apply_eq]
    · simp only [lf, Pi.zero_apply, Matrix.one_apply_ne (Fin.castSucc_ne_last b).symm]
  · refine Fin.lastCases ?_ (fun b => ?_) j
    · simp only [fl, Matrix.one_apply_ne (Fin.castSucc_ne_last a)]
    · simp only [ff, Matrix.one_apply, Fin.castSucc_inj]

end RKResearch.Certified.LowerBorderMatrix

namespace RKResearch.Certified.LowerBorderMatrix

open scoped Matrix
variable {n : ℕ} {R : Type*} [Ring R]

/-- One square left inverse and one genuine row decode suffice for the
unit lower-bordered left inverse. -/
theorem left_inverse_of_row_decode (D A : Matrix (Fin n) (Fin n) R)
    (w t : Fin n → R) (top : D*A = 1) (bottom : w ᵥ* A = t) :
    extend D (-w) * extend A t = 1 := by
  rw [extend_mul, top, Matrix.neg_vecMul, bottom, neg_add_cancel, extend_one_zero]

end RKResearch.Certified.LowerBorderMatrix
