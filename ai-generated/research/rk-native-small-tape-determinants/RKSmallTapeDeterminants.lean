module

public import Mathlib.LinearAlgebra.Matrix.Adjugate

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-! # Three- and four-row determinant evaluation for coefficient tapes

The tape operations need not themselves be a ring. An evaluation
preserving addition, subtraction and multiplication is enough.
-/
namespace RKResearch.Certified.Arithmetic.SmallTapeDeterminants

open scoped Matrix

def det3With {T : Type*} (add sub mul : T → T → T)
    (A : Fin 3 → Fin 3 → T) : T :=
  let a := mul (A 0 0) (sub (mul (A 1 1) (A 2 2)) (mul (A 1 2) (A 2 1)))
  let b := mul (A 0 1) (sub (mul (A 1 0) (A 2 2)) (mul (A 1 2) (A 2 0)))
  let c := mul (A 0 2) (sub (mul (A 1 0) (A 2 1)) (mul (A 1 1) (A 2 0)))
  add (sub a b) c

def det4With {T : Type*} (add sub mul : T → T → T)
    (A : Fin 4 → Fin 4 → T) : T :=
  let t (j : Fin 4) := mul (A 0 j)
    (det3With add sub mul (fun i k => A i.succ (j.succAbove k)))
  sub (add (sub (t 0) (t 1)) (t 2)) (t 3)

section Evaluation

variable {T R : Type*} [CommRing R] {add sub mul : T → T → T}
    (f : T → R)
    (ha : ∀ a b, f (add a b) = f a + f b)
    (hs : ∀ a b, f (sub a b) = f a - f b)
    (hm : ∀ a b, f (mul a b) = f a * f b)

include ha hs hm

theorem evaluate_det3With (A : Fin 3 → Fin 3 → T) :
    f (det3With add sub mul A) = (Matrix.of fun i j => f (A i j)).det := by
  rw [Matrix.det_fin_three]
  simp only [det3With, ha, hs, hm, Matrix.of_apply]
  ring

theorem evaluate_det4With (A : Fin 4 → Fin 4 → T) :
    f (det4With add sub mul A) = (Matrix.of fun i j => f (A i j)).det := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [det4With, ha, hs, hm, evaluate_det3With f ha hs hm]
  have minor (j : Fin 4) :
      (Matrix.of (fun i k : Fin 3 => f (A i.succ (j.succAbove k)))).det =
        ((Matrix.of fun i k => f (A i k)).submatrix Fin.succ j.succAbove).det := rfl
  simp only [minor, Matrix.of_apply]
  norm_num <;> ring

end Evaluation

/-- A kernel vector with a nonzero coordinate kills every selected square
row submatrix of a matrix over a domain. -/
theorem selected_det_eq_zero {R : Type*} [CommRing R] [IsDomain R]
    {m n : ℕ} {A : Fin m → Fin n → R} {v : Fin n → R}
    (h : ∀ i, ∑ j, A i j * v j = 0)
    {p : Fin n} (hp : v p ≠ 0) (rows : Fin n → Fin m) :
    (Matrix.of fun i j => A (rows i) j).det = 0 := by
  have hv : (Matrix.of fun i j => A (rows i) j) *ᵥ v = 0 := by
    funext i
    simpa only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] using h (rows i)
  exact Matrix.det_eq_zero_of_mulVec_eq_zero_of_mem_nonZeroDivisors hv
    (mem_nonZeroDivisors_of_ne_zero hp)

#print axioms evaluate_det3With
#print axioms evaluate_det4With
#print axioms selected_det_eq_zero

end RKResearch.Certified.Arithmetic.SmallTapeDeterminants
