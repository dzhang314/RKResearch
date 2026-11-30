module
public import ERKNativeFinitePolynomialMultiplier
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Div
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12

open Polynomial
variable {K : Type*} [Field K]

/-- A polynomial of arbitrary degree vanishing on a full
distinct grid of a monic polynomial is divisible by it. The
verified remainder argument does not use a root solver. -/
theorem exact_quotient_on_full_monic_grid
    (M : Finset K) (D : K[X]) (mon : D.Monic) (many : 0<M.card)
    (Ddeg : D.natDegree=M.card) (root : ∀ x∈M,D.eval x=0)
    (F : K[X]) (zeros : ∀ x∈M,F.eval x=0) : D∣F := by
  have off : D≠1 := by
    intro e
    rw [e,natDegree_one] at Ddeg
    omega
  have deg := (natDegree_modByMonic_lt F mon off).trans_eq Ddeg
  have van : F %ₘ D=0 := equal_poly_of_natDegree_lt_finite_grid M deg
    (by rw [natDegree_zero]; exact many) (fun x hx=>by
      rw [modByMonic_eq_sub_mul_div,eval_sub,eval_mul,root x hx,zero_mul,sub_zero,zeros x hx,eval_zero])
  exact (modByMonic_eq_zero_iff_dvd mon).mp van

/-- Top coefficient of a product at two explicit degree ceilings,
including coefficients where one of the polynomials drops degree. -/
theorem padded_top_product_coeff (P Q : K[X]) {m n : ℕ}
    (p : P.natDegree≤m) (q : Q.natDegree≤n) :
    (P*Q).coeff (m+n)=P.coeff m*Q.coeff n := by
  by_cases ep : P.natDegree=m
  · by_cases eq : Q.natDegree=n
    · rw [←ep,←eq,coeff_mul_degree_add_degree,coeff_natDegree,coeff_natDegree]
    · have lt : Q.natDegree<n := lt_of_le_of_ne q eq
      have b := natDegree_mul_le (p:=P) (q:=Q)
      rw [coeff_eq_zero_of_natDegree_lt (by omega : (P*Q).natDegree<m+n),
        coeff_eq_zero_of_natDegree_lt lt,mul_zero]
  · have lt : P.natDegree<m := lt_of_le_of_ne p ep
    have b := natDegree_mul_le (p:=P) (q:=Q)
    rw [coeff_eq_zero_of_natDegree_lt (by omega : (P*Q).natDegree<m+n),
      coeff_eq_zero_of_natDegree_lt lt,zero_mul]

/-- A degree-four lift of a clock multiple is obtained by
subtracting the exact monic quintic alias. -/
theorem five_grid_degree_four_clock_lift
    (M : Finset K) (five : M.card=5) (D : K[X]) (mon : D.Monic)
    (Ddeg : D.natDegree=5) (root : ∀ x∈M,D.eval x=0)
    (U V : K[X]) (u : U.natDegree≤4) (v : V.natDegree≤4)
    (values : ∀ x∈M,V.eval x=x*U.eval x) :
    V=X*U-C (U.coeff 4)*D := by
  have top : D.coeff 5=1 := by rw [←Ddeg,coeff_natDegree,mon.leadingCoeff]
  have old : (X*U).natDegree≤5 :=
    natDegree_mul_le.trans (by rw [natDegree_X];omega)
  have ald : (C (U.coeff 4)*D).natDegree≤5 := natDegree_C_mul_le _ _ |>.trans Ddeg.le
  have nx : ((X:K[X])*U).coeff 5=U.coeff 4 := coeff_X_mul U 4
  have degree : (X*U-C (U.coeff 4)*D).natDegree≤4 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro n hn
    by_cases last : n=5
    · rw [last,coeff_sub,nx,coeff_C_mul,top,mul_one,sub_self]
    · have lt : 5<n := by omega
      rw [coeff_sub,coeff_eq_zero_of_natDegree_lt (old.trans_lt lt),
        coeff_eq_zero_of_natDegree_lt (ald.trans_lt lt),sub_self]
  apply equal_poly_of_natDegree_lt_finite_grid M (by omega) (by omega)
  intro x hx
  rw [values x hx,eval_sub,eval_mul,eval_mul,eval_X,root x hx,mul_zero,sub_zero]

/-- Actual polynomial derivative of the anchored clock lifts.
This is the precise rank-one commutator used in the fixed-grid
small-head completion proof. -/
theorem five_grid_anchored_clock_commutator
    (M : Finset K) (five : M.card=5) (D : K[X]) (mon : D.Monic)
    (Ddeg : D.natDegree=5) (root : ∀ x∈M,D.eval x=0)
    (U V : K[X]) (u : U.natDegree≤4) (v : V.natDegree≤4)
    (values : ∀ x∈M,V.eval x=x*U.eval x)
    {x : K} (hx : x∈M) :
    (((X:K[X])^2*V).derivative).eval x=
      x*(((X:K[X])^2*U).derivative).eval x+x^2*U.eval x-
        U.coeff 4*(x^2*D.derivative.eval x) := by
  rw [five_grid_degree_four_clock_lift M five D mon Ddeg root U V u v values]
  simp only [derivative_mul,derivative_sub,derivative_C,derivative_X_pow,derivative_X,
    eval_add,eval_sub,eval_mul,eval_pow,eval_X,eval_C,eval_zero,eval_one,root x hx]
  norm_num
  <;> ring

#print axioms exact_quotient_on_full_monic_grid
#print axioms five_grid_anchored_clock_commutator

end RKResearch.Certified.Graded.ERK12
end
