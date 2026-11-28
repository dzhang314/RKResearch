module

public import RKCert.ReviewedNative.CubicQuadraticQuadraticReplay
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Tactic.NormNum

@[expose] public section

namespace RKResearch.Certified.CubicQuadraticQuadraticReplay
open Polynomial
open scoped Polynomial
variable {K : Type*} [Field K] [IsAlgClosed K]

theorem cubic_root (u v w : K) :
    ∃ x : K, x^3 = u+x*v+x^2*w := by
  let P : K[X] := X^3-(C u+C v*X+C w*X^2)
  have hP : P.coeff 3 ≠ 0 := by
    simp [P,coeff_sub,coeff_add,coeff_X_pow,coeff_C,coeff_C_mul_X,coeff_C_mul_X_pow]
  have hd : P.degree ≠ 0 := by
    intro h
    have e := Polynomial.le_degree_of_ne_zero hP
    rw [h] at e
    norm_num at e
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_root P hd
  refine ⟨x,?_⟩
  have e : x^3-(u+v*x+w*x^2)=0 := by simpa [Polynomial.IsRoot,P] using hx
  simpa only [mul_comm v x,mul_comm w (x^2)] using sub_eq_zero.mp e

theorem quadratic_root (u v : K) : ∃ x : K, x^2 = u+x*v := by
  let P : K[X] := X^2-(C u+C v*X)
  have hP : P.coeff 2 ≠ 0 := by
    simp [P,coeff_sub,coeff_add,coeff_X_pow,coeff_C,coeff_C_mul_X]
  have hd : P.degree ≠ 0 := by
    intro h
    have e := Polynomial.le_degree_of_ne_zero hP
    rw [h] at e
    norm_num at e
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_root P hd
  refine ⟨x,?_⟩
  have e : x^2-(u+v*x)=0 := by simpa [Polynomial.IsRoot,P] using hx
  simpa only [mul_comm v x] using sub_eq_zero.mp e

theorem roots_in_algClosed (L : Reductions) : ∃ x y z : K, Roots L x y z := by
  obtain ⟨x,hx⟩ := cubic_root (L.inner.1:K) (L.inner.2.1:K) (L.inner.2.2:K)
  obtain ⟨y,hy⟩ := quadratic_root
    (CubicCubicQuadraticReplay.val3 x L.middle.1)
    (CubicCubicQuadraticReplay.val3 x L.middle.2)
  obtain ⟨z,hz⟩ := quadratic_root (val6 x y L.outer.1) (val6 x y L.outer.2)
  exact ⟨x,y,z,⟨hx,hy,hz⟩⟩
end RKResearch.Certified.CubicQuadraticQuadraticReplay

#print axioms RKResearch.Certified.CubicQuadraticQuadraticReplay.roots_in_algClosed
