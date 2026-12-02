module

public import RKFormalPrimitiveMarkKernel

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-! # Two forward primitive marks determine the two-ended cubic shape -/
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen
open Polynomial NativeMoments
open scoped Classical

noncomputable section
variable {K : Type*} [Field K] [CharZero K]

def twoEndedForwardQuadratic (x : K) : K[X] :=
  monomial 2 1+monomial 1 (-(6/5:K)*x)+monomial 0 ((3/10:K)*x^2)

def twoEndedForwardCubic (x u : K) : K[X] :=
  monomial 3 1+monomial 2 (u-(12/7:K)*x)+
    monomial 1 ((6/7:K)*x^2-(6/5:K)*x*u)+
    monomial 0 (-(4/35:K)*x^3+(3/10:K)*x^2*u)

theorem two_ended_forward_cubic_add (x u : K) :
    twoEndedForwardCubic x u=twoEndedForwardCubic x 0+C u*twoEndedForwardQuadratic x := by
  letI : Infinite K := Infinite.of_injective (fun n : ℕ=>(n:K)) Nat.cast_injective
  apply Polynomial.funext
  intro z
  simp only [twoEndedForwardCubic,twoEndedForwardQuadratic,eval_add,eval_mul,eval_C,eval_monomial,
    pow_zero,pow_one,mul_one,one_mul]
  ring

private theorem quadratic_marks (x : K) (k : Fin 2) :
    (primitive (X^(1+k.val)*twoEndedForwardQuadratic x)).eval x=0 := by
  simp only [twoEndedForwardQuadratic,mul_add,map_add,eval_add,X_pow_mul_monomial,
    primitive_monomial,eval_monomial]
  fin_cases k <;> norm_num <;> ring

private theorem cubic_marks (x : K) (k : Fin 2) :
    (primitive (X^(1+k.val)*twoEndedForwardCubic x 0)).eval x=0 := by
  simp only [twoEndedForwardCubic,mul_add,map_add,eval_add,X_pow_mul_monomial,
    primitive_monomial,eval_monomial]
  fin_cases k <;> norm_num <;> ring

private theorem degree_drop {P Q : K[X]} {n : ℕ} (n0 : 0<n)
    (pd : P.natDegree≤n) (qd : Q.natDegree≤n) (top : P.coeff n=Q.coeff n) :
    (P-Q).natDegree≤n-1 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  by_cases e : j=n
  · rw [e,coeff_sub,top,sub_self]
  · rw [coeff_sub,coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree<j),
      coeff_eq_zero_of_natDegree_lt (by omega : Q.natDegree<j),sub_zero]

private theorem quadratic_degree (x : K) : (twoEndedForwardQuadratic x).natDegree≤2 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  have a : (2:ℕ)≠j := by omega
  have b : (1:ℕ)≠j := by omega
  have c : (0:ℕ)≠j := by omega
  simp only [twoEndedForwardQuadratic,coeff_add,coeff_monomial_apply,a,b,c,ite_false,zero_add]

private theorem cubic_degree (x u : K) : (twoEndedForwardCubic x u).natDegree≤3 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  have a : (3:ℕ)≠j := by omega
  have b : (2:ℕ)≠j := by omega
  have c : (1:ℕ)≠j := by omega
  have d : (0:ℕ)≠j := by omega
  simp only [twoEndedForwardCubic,coeff_add,coeff_monomial_apply,a,b,c,d,ite_false,zero_add]

private theorem quad_top (x : K) : (twoEndedForwardQuadratic x).coeff 2=1 := by
  simp only [twoEndedForwardQuadratic,coeff_add,coeff_monomial_apply]
  norm_num

private theorem cub_top (x u : K) : (twoEndedForwardCubic x u).coeff 3=1 := by
  simp only [twoEndedForwardCubic,coeff_add,coeff_monomial_apply]
  norm_num

theorem two_ended_forward_nonzero_not_linear {P : K[X]} (pn : P≠0)
    {x : K} (xn : x≠0)
    (paid : ∀ k : Fin 2,(primitive (X^(1+k.val)*P)).eval x=0) : 2≤P.natDegree := by
  by_contra! lt
  exact pn (primitive_shifted_marks_detect_at (d:=1) (by omega) xn 1 paid)

theorem two_ended_forward_monic_quadratic_shape {P : K[X]} (pm : P.Monic)
    (pd : P.natDegree=2) {x : K} (xn : x≠0)
    (paid : ∀ k : Fin 2,(primitive (X^(1+k.val)*P)).eval x=0) :
    P=twoEndedForwardQuadratic x := by
  have top : P.coeff 2=(twoEndedForwardQuadratic x).coeff 2 := by
    rw [quad_top,←pd,coeff_natDegree]
    exact pm
  have low : (P-twoEndedForwardQuadratic x).natDegree≤1 :=
    degree_drop (by decide) pd.le (quadratic_degree x) top
  apply sub_eq_zero.mp (primitive_shifted_marks_detect_at low xn 1 ?_)
  intro k
  simp only [mul_sub,map_sub,eval_sub,paid k,quadratic_marks x k,sub_self]

theorem two_ended_forward_monic_cubic_shape {P : K[X]} (pm : P.Monic)
    (pd : P.natDegree=3) {x : K} (xn : x≠0)
    (paid : ∀ k : Fin 2,(primitive (X^(1+k.val)*P)).eval x=0) :
    ∃ u : K,P=twoEndedForwardCubic x u := by
  let Q := P-twoEndedForwardCubic x 0
  have top : P.coeff 3=(twoEndedForwardCubic x 0).coeff 3 := by
    rw [cub_top,←pd,coeff_natDegree]
    exact pm
  have qd : Q.natDegree≤2 := degree_drop (by decide) pd.le (cubic_degree x 0) top
  let u := Q.coeff 2
  let R := C u*twoEndedForwardQuadratic x
  have rd : R.natDegree≤2 := (natDegree_C_mul_le _ _).trans (quadratic_degree x)
  have mt : Q.coeff 2=R.coeff 2 := by
    change Q.coeff 2=(C u*twoEndedForwardQuadratic x).coeff 2
    rw [coeff_C_mul,quad_top,mul_one]
  have low : (Q-R).natDegree≤1 := degree_drop (by decide) qd rd mt
  have q0 (k : Fin 2) : (primitive (X^(1+k.val)*Q)).eval x=0 := by
    simp only [Q,mul_sub,map_sub,eval_sub,paid k,cubic_marks x k,sub_self]
  have r0 (k : Fin 2) : (primitive (X^(1+k.val)*R)).eval x=0 := by
    have e : X^(1+k.val)*R=C u*(X^(1+k.val)*twoEndedForwardQuadratic x) := by dsimp [R]; ring
    rw [e,←smul_eq_C_mul,map_smul,eval_smul,quadratic_marks,smul_zero]
  have eq : Q=R := sub_eq_zero.mp (primitive_shifted_marks_detect_at low xn 1 (fun k=>by
    simp only [mul_sub,map_sub,eval_sub,q0 k,r0 k,sub_self]))
  refine ⟨u,?_⟩
  rw [two_ended_forward_cubic_add,←show R=C u*twoEndedForwardQuadratic x from rfl,←eq]
  dsimp only [Q]
  ring

#print axioms two_ended_forward_nonzero_not_linear
#print axioms two_ended_forward_monic_quadratic_shape
#print axioms two_ended_forward_monic_cubic_shape

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
