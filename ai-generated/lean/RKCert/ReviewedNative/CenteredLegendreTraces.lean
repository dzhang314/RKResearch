module

public import Mathlib.FieldTheory.Separable
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

namespace RKResearch.Certified
open Polynomial
open scoped Polynomial

variable (K : Type*) [Field K] [CharZero K]

/-- Eight times the shifted Legendre quartic after centering the
physical clock, and its consecutive centered cubic. -/
noncomputable def centeredQuartic : K[X] := C 560*X^4-C 120*X^2+C 3
noncomputable def centeredCubic : K[X] := C 20*X^3-C 3*X

theorem centeredQuartic_degree : (centeredQuartic K).natDegree=4 := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · unfold centeredQuartic
    refine (natDegree_add_le _ _).trans (max_le ?_ (by simp))
    refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · exact (natDegree_C_mul_le _ _).trans (by simp)
    · exact (natDegree_C_mul_le _ _).trans (by simp)
  · norm_num [centeredQuartic,coeff_sub,coeff_add,coeff_C_mul,coeff_X_pow,coeff_C]

theorem centeredCubic_degree : (centeredCubic K).natDegree=3 := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · unfold centeredCubic
    refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · exact (natDegree_C_mul_le _ _).trans (by simp)
    · exact (natDegree_C_mul_le _ _).trans (by simp)
  · norm_num [centeredCubic,coeff_sub,coeff_C_mul,coeff_X_pow,coeff_C,coeff_X]

theorem centeredTraces_coprime : IsCoprime (centeredQuartic K) (centeredCubic K) := by
  have e : (1-C 15*X^2)*centeredQuartic K+
      (C 420*X^3-C 55*X)*centeredCubic K=C 3 := by
    unfold centeredQuartic centeredCubic
    simp only [C_ofNat]
    ring
  refine ⟨C (1/3)*(1-C 15*X^2), C (1/3)*(C 420*X^3-C 55*X),?_⟩
  rw [mul_assoc,mul_assoc,←mul_add,e,←C_mul]
  norm_num

theorem centeredQuartic_squarefree : Squarefree (centeredQuartic K) := by
  have d : (centeredQuartic K).derivative=C 2240*X^3-C 240*X := by
    simp only [centeredQuartic,derivative_add,derivative_sub,derivative_C_mul,derivative_C,
      derivative_X_pow]
    norm_num [C_ofNat]; ring
  have e : (C 32-C 560*X^2)*centeredQuartic K+
      (C 140*X^3-C 23*X)*(centeredQuartic K).derivative=C 96 := by
    rw [d]
    unfold centeredQuartic
    simp only [C_ofNat]
    ring
  apply Separable.squarefree
  refine ⟨C (1/96)*(C 32-C 560*X^2),C (1/96)*(C 140*X^3-C 23*X),?_⟩
  rw [mul_assoc,mul_assoc,←mul_add,e,←C_mul]
  norm_num

omit [CharZero K] in
theorem centered_trace_reflection (t : K) :
    (centeredQuartic K).eval (-t)=(centeredQuartic K).eval t ∧
    (centeredCubic K).eval (-t)=-(centeredCubic K).eval t := by
  constructor <;> simp only [centeredQuartic,centeredCubic,eval_add,eval_sub,eval_mul,eval_C,eval_X,eval_pow] <;> ring

end RKResearch.Certified
