module

public import RKCert.ReviewedNative.SDIRK8ClockTensorQ18WidthFour
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Tactic.FinCases

@[expose] public section

/-! First actual triangular face block: the outer offset is 18
and the inner offset is zero. No evaluated weight or coefficient
fixture is introduced. -/
namespace RKResearch.Certified.Graded.DepthNine.RegularClock.KroneckerSource
open Polynomial

variable {R : Type*} [CommRing R]

def q18OriginalHead (R : Type*) [CommRing R] : Fin 4→R :=
  ![832,-243200,34270976,-3102883840]

noncomputable def q18HeadPolynomial : R[X] :=
  C (832:R)+C (-243200:R)*X+C (34270976:R)*X^2+C (-3102883840:R)*X^3

theorem q18_head_polynomial_coeff (j : Fin 4) :
    (q18HeadPolynomial:R[X]).coeff j.val=q18OriginalHead R j := by
  fin_cases j <;>
    simp [q18HeadPolynomial,q18OriginalHead,coeff_add,coeff_C_mul,coeff_X,coeff_X_pow,coeff_C]

/-- Before the substitution W=tY, shift the opening to c+W. -/
noncomputable def q18ShiftedHead (u c : R) : (R[X])[X] :=
  C q18HeadPolynomial*(C (C u)*(X+C (C c)))^18

theorem coeff_one_inner_atom (p : R[X]) (u c : R) (i k j : ℕ) :
    ((C p*(C (C u)*(X+C (C c)))^i).coeff k).coeff j=
      p.coeff j*(u^i*(c^(i-k)*(i.choose k : R))) := by
  rw [mul_pow,←C_pow,coeff_C_mul,coeff_C_mul,coeff_X_add_C_pow]
  have w : (C u:R[X])^i*((C c:R[X])^(i-k)*(i.choose k:R[X]))=
      C (u^i*(c^(i-k)*(i.choose k:R))) := by simp only [map_mul,map_pow,map_natCast]
  rw [w,coeff_mul_C]

/-- The ten triangular q18 coefficients in one theorem. The
binomial weights are not expanded into a new table. -/
theorem q18_head_triangle (u c : R) (j : Fin 4) (k : ℕ) (hk : k≤j.val) :
    (((q18ShiftedHead u c).comp (C (X:R[X])*X)).coeff k).coeff j.val=
      q18OriginalHead R ⟨j.val-k,(Nat.sub_le _ _).trans_lt j.isLt⟩*
        (u^18*(c^(18-k)*(Nat.choose 18 k : R))) := by
  rw [comp_C_mul_X_coeff,coeff_mul_X_pow',if_pos hk,q18ShiftedHead,coeff_one_inner_atom]
  exact congrArg (fun a=>a*(u^18*(c^(18-k)*(Nat.choose 18 k:R))))
    (q18_head_polynomial_coeff ⟨j.val-k,(Nat.sub_le _ _).trans_lt j.isLt⟩)

end RKResearch.Certified.Graded.DepthNine.RegularClock.KroneckerSource
