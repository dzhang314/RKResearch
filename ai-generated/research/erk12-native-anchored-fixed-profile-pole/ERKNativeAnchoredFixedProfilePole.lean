module
public import ERK12NativeAnchoredGridPrimitive
public import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12
open Polynomial
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [CharZero K]

/-- The inverse of a paid original-grid primitive can be read
from any verified degree-four anchored interpolant, with no
inverse tableau or reverse order. -/
theorem paid_anchored_primitive_inverse_is_derivative
    (M : Finset K) (five : M.card=5) (x0 : ∀ x ∈ M,x ≠ 0)
    {f U : K[X]} (fd : f.natDegree ≤ 5) (f0 : f.eval 0=0)
    (Ud : U.natDegree ≤ 4)
    (same : ∀ x ∈ M,(primitive f).eval x=x^2*U.eval x) :
    f=((X:K[X])^2*U).derivative := by
  obtain ⟨V,Vd,rep⟩ := reviewed_anchored_quintic_primitive_double_factor f fd f0
  have eq : V=U := by
    apply equal_poly_of_natDegree_lt_finite_grid M (by omega) (by omega)
    intro x hx
    have now := same x hx
    rw [rep,eval_mul,eval_pow,eval_X] at now
    exact mul_left_cancel₀ (pow_ne_zero 2 (x0 x hx)) now
  rw [←eq,←rep,derivative_of_reviewed_primitive]

/-- At least three distinct reads cannot make a genuine simple
reciprocal pole into an affine polynomial. -/
theorem affine_reciprocal_grid_false (S : Finset K) (room : 2<S.card)
    (a v : K) (v0 : v ≠ 0) (Q : K[X]) (Qd : Q.natDegree ≤ 1)
    (law : ∀ x ∈ S,(x-a)*Q.eval x=v) : False := by
  have dl : ((X-C a)*Q).natDegree ≤ 2 := by
    have b := natDegree_mul_le (p:=X-C a) (q:=Q)
    rw [natDegree_X_sub_C] at b
    omega
  have e : (X-C a)*Q=C v := by
    apply equal_poly_of_natDegree_lt_finite_grid S (dl.trans_lt room) (by rw [natDegree_C]; exact (by decide : 0 < 2).trans room)
    intro x hx
    simpa only [eval_mul,eval_sub,eval_X,eval_C] using law x hx
  have r := congrArg (fun P : K[X]=>P.eval a) e
  simp only [eval_mul,eval_sub,eval_X,eval_C,sub_self,zero_mul] at r
  exact v0 r.symm

/-- Inverse derivative ratio of a genuine anchored monomial
of degree at least two, with arbitrary nonzero scaling. -/
theorem paid_monomial_degree_ge_two_affine_false
    (M S : Finset K) (five : M.card=5) (inc : S ⊆ M) (three : 2<S.card)
    (x0 : ∀ x ∈ M,x ≠ 0)
    {f Q : K[X]} (fd : f.natDegree ≤ 5) (f0 : f.eval 0=0) (Qd : Q.natDegree ≤ 1)
    {k : K} (k0 : k ≠ 0) {j : ℕ} (small : 2 ≤ j ∧ j ≤ 4)
    (values : ∀ x ∈ M,(primitive f).eval x=k*x^j)
    (reads : ∀ x ∈ S,f.eval x=(k*x^j)*Q.eval x) : False := by
  let U : K[X] := C k*X^(j-2)
  have ud : U.natDegree ≤ 4 := by
    apply (natDegree_C_mul_le k _).trans
    rw [natDegree_X_pow]
    omega
  have rep : (X:K[X])^2*U=C k*X^j := by
    calc
      _ = C k*((X:K[X])^(j-2)*X^2) := by dsimp only [U]; ring
      _ = _ := by rw [←pow_add,show j-2+2=j by omega]
  have same (x : K) (hx : x ∈ M) : (primitive f).eval x=x^2*U.eval x := by
    have e := congrArg (fun P : K[X]=>P.eval x) rep
    change ((X:K[X])^2*U).eval x=(C k*X^j).eval x at e
    simp only [eval_mul,eval_pow,eval_X,eval_C] at e
    rw [values x hx,e]
  have inv := paid_anchored_primitive_inverse_is_derivative M five x0 fd f0 ud same
  have ratio (x : K) (hx : x ∈ S) : (x-0)*Q.eval x=(j:K) := by
    have h := reads x hx
    rw [inv,rep,derivative_C_mul,derivative_X_pow,eval_mul,eval_C,eval_mul,eval_C,eval_pow,eval_X] at h
    have powE : x^j=x^(j-1)*x := by rw [←pow_succ,show j-1+1=j by omega]
    -- Rewrite just the input weight, leaving the evaluated derivative unchanged.
    nth_rw 1 [powE] at h
    have nz : k*x^(j-1) ≠ 0 := mul_ne_zero k0 (pow_ne_zero _ (x0 x (inc hx)))
    apply mul_left_cancel₀ nz
    rw [sub_zero]
    linear_combination -h
  exact affine_reciprocal_grid_false S three 0 (j:K)
    (Nat.cast_ne_zero.mpr (by omega)) Q Qd ratio

#print axioms paid_anchored_primitive_inverse_is_derivative
#print axioms affine_reciprocal_grid_false
#print axioms paid_monomial_degree_ge_two_affine_false
end
end RKResearch.Certified.Graded.ERK12
end
