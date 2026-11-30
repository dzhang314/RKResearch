module
public import ERKNativeFinitePolynomialMultiplier
public import RKCert.ReviewedNative.GradedPrimitives

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12

open Polynomial
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [CharZero K]

theorem derivative_of_reviewed_primitive (P : K[X]) : (primitive P).derivative=P := by
  ext k
  rw [coeff_derivative,primitive_coeff_succ]
  simpa only [Nat.cast_add,Nat.cast_one] using
    div_mul_cancel₀ (P.coeff k) (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k) : ((k+1:ℕ):K)≠0)

theorem reviewed_anchored_quintic_primitive_double_factor
    (f : K[X]) (degree : f.natDegree≤5) (anchor : f.eval 0=0) :
    ∃ P : K[X],P.natDegree≤4 ∧ primitive f=(X:K[X])^2*P := by
  have a0 : f.coeff 0=0 := by rwa [coeff_zero_eq_eval_zero]
  have div : (X:K[X])^2∣primitive f := by
    apply X_pow_dvd_iff.mpr
    intro n hn
    have split : n=0 ∨ n=1 := by omega
    rcases split with rfl|rfl
    · exact primitive_coeff_zero f
    · change (primitive f).coeff (0+1)=0
      rw [primitive_coeff_succ,a0,zero_div]
  obtain ⟨P,rep⟩ := div
  refine ⟨P,?_,rep⟩
  by_cases z : P=0
  · simp [z]
  have top := primitive_natDegree_le degree
  rw [rep,natDegree_X_pow_mul 2 z] at top
  omega

/-- Five nonzero scalar model reads determine the degree-four
quotient of a genuine doubly anchored primitive. This is the
typed inverse-grid adapter, not an assumption about reverse order. -/
theorem reviewed_primitive_five_grid_inverse
    (M : Finset K) (five : M.card=5) (nonzero : ∀ x∈M,x≠0)
    (f : K[X]) (degree : f.natDegree≤5) (anchor : f.eval 0=0)
    (v : K→K) (values : ∀ x∈M,(primitive f).eval x=v x) :
    ((X:K[X])^2*(Lagrange.interpolate M id (fun x=>v x/x^2))).derivative=f := by
  obtain ⟨P,pd,rep⟩ := reviewed_anchored_quintic_primitive_double_factor f degree anchor
  let U := Lagrange.interpolate M id (fun x=>v x/x^2)
  have Udeg : U.natDegree≤4 := by
    by_cases z : U=0
    · simp [z]
    · have h := Lagrange.degree_interpolate_lt (s:=M) (v:=id)
        (fun x : K=>v x/x^2) (Set.injOn_id (M:Set K))
      change U.degree < (M.card:WithBot ℕ) at h
      have d : U.natDegree<M.card := (natDegree_lt_iff_degree_lt z).mpr h
      omega
  have matchValues (x : K) (hx : x∈M) : U.eval x=P.eval x := by
    have read : U.eval x=v x/x^2 :=
      Lagrange.eval_interpolate_at_node (s:=M) (v:=id) (fun x : K=>v x/x^2)
        (Set.injOn_id (M:Set K)) hx
    have eq := values x hx
    rw [rep,eval_mul,eval_pow,eval_X] at eq
    rw [read,←eq,mul_comm,mul_div_cancel_right₀ _ (pow_ne_zero _ (nonzero x hx))]
  have same : U=P := equal_poly_of_natDegree_lt_finite_grid M (by omega) (by omega) matchValues
  change (((X:K[X])^2*U).derivative)=f
  rw [same,←rep,derivative_of_reviewed_primitive]

#print axioms reviewed_primitive_five_grid_inverse

end
end RKResearch.Certified.Graded.ERK12
end
