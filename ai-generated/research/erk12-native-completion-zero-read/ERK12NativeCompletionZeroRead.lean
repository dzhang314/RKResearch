module
public import ERK12NativeAnchoredDerivativeFamily
import Mathlib.Algebra.Polynomial.Degree.TrailingDegree
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12

open Polynomial
open scoped Classical
variable {K : Type*} [Field K] [CharZero K]

private theorem coeff_X_derivative (U : K[X]) (n : ℕ) :
    (X*U.derivative).coeff n=(n:K)*U.coeff n := by
  cases n with
  | zero => simp
  | succ n =>
    rw [coeff_X_mul,coeff_derivative,Nat.cast_succ,mul_comm]

/-- The lowest actually nonzero coefficient forbids a nonzero
shift in this anchored derivative equation. -/
theorem anchored_eigen_shift_ne_zero_false {a lam : K} (a0 : a≠0)
    {U : K[X]} (U0 : U≠0)
    (eq : (X-C a)*(C 2*U+X*U.derivative)=C lam*(X*U)) : False := by
  let n := U.natTrailingDegree
  let V := C 2*U+X*U.derivative
  have cV (k : ℕ) : V.coeff k=(2+(k:K))*U.coeff k := by
    change (C 2*U+X*U.derivative).coeff k=_
    rw [coeff_add,coeff_C_mul,coeff_X_derivative]
    ring
  have cv : (X*V).coeff n=0 := by
    cases hn : n with
    | zero => simp
    | succ k =>
      rw [coeff_X_mul,cV,coeff_eq_zero_of_lt_natTrailingDegree (show k<U.natTrailingDegree by
        change k<n; omega),mul_zero]
  have cu : (X*U).coeff n=0 := by
    cases hn : n with
    | zero => simp
    | succ k =>
      rw [coeff_X_mul,coeff_eq_zero_of_lt_natTrailingDegree (show k<U.natTrailingDegree by
        change k<n; omega)]
  have res := congrArg (fun P : K[X]=>P.coeff n) eq
  change ((X-C a)*V).coeff n=(C lam*(X*U)).coeff n at res
  rw [sub_mul,coeff_sub,coeff_C_mul,coeff_C_mul,cv,cu,cV,mul_zero,zero_sub] at res
  have top : U.coeff n≠0 := coeff_natTrailingDegree_ne_zero.mpr U0
  have nn : (2+(n:K))≠0 := by exact_mod_cast (show 2+n≠0 by omega)
  exact (neg_ne_zero.mpr (mul_ne_zero a0 (mul_ne_zero nn top))) res

private theorem derive_anchored_eigen_relation
    (M : Finset K) (five : M.card=5) {a : K} (a0 : a≠0) (ain : a∈M)
    (z : K→K) (nz : ∀ x∈M,x≠0 ∧ z x≠0)
    (U : K[X]) (u : U.natDegree≤4) (utop : U.coeff 4=0) (lam : K)
    (v : ∀ x∈M,x^2*U.eval x=(x-a)*z x)
    (d : ∀ x∈M,(((X:K[X])^2*U).derivative).eval x=z x*lam) : False := by
  have nonzero : U≠0 := by
    intro uz
    obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0<(M.erase a).card by
      rw [Finset.card_erase_of_mem ain,five]; decide)
    have e := v x (Finset.mem_of_mem_erase hx)
    rw [uz,eval_zero,mul_zero] at e
    exact (mul_ne_zero (sub_ne_zero.mpr (Finset.ne_of_mem_erase hx))
      (nz x (Finset.mem_of_mem_erase hx)).2) e.symm
  have u3 : U.natDegree≤3 := natDegree_le_iff_coeff_eq_zero.mpr (fun k hk=>by
    by_cases h : k=4
    · rwa [h]
    · exact coeff_eq_zero_of_natDegree_lt (by omega))
  let G := C (2:K)*U+X*U.derivative
  have g3 : G.natDegree≤3 := by
    have left : (C (2:K)*U).natDegree≤3 := (natDegree_C_mul_le _ _).trans u3
    have right : ((X:K[X])*U.derivative).natDegree≤3 := by
      have cap := natDegree_mul_le (p:=(X:K[X])) (q:=U.derivative)
      rw [natDegree_X] at cap
      have hd := natDegree_derivative_le U
      omega
    exact natDegree_add_le_of_degree_le left right
  have left : ((X-C a)*G).natDegree≤4 := by
    apply natDegree_mul_le.trans
    rw [natDegree_X_sub_C]
    omega
  have right : (C lam*(X*U)).natDegree≤4 := by
    apply (natDegree_C_mul_le _ _).trans
    apply natDegree_mul_le.trans
    rw [natDegree_X]
    omega
  apply anchored_eigen_shift_ne_zero_false (lam:=lam) a0 nonzero
  change (X-C a)*G=C lam*(X*U)
  have many : 4<M.card := by rw [five]; decide
  apply equal_poly_of_natDegree_lt_finite_grid M (left.trans_lt many) (right.trans_lt many)
  intro x hx
  have e := v x hx
  have eq := d x hx
  rw [anchored_lift_derivative_eval] at eq
  simp only [G,eval_add,eval_mul,eval_sub,eval_C,eval_X]
  apply mul_left_cancel₀ (nz x hx).1
  linear_combination (x-a)*eq - lam*e

/-- If the commutator's top reads all vanish, a full-support
degree-one or degree-two invariant family is impossible at a
nonzero model completion. No Jacobi formula is used here. -/
theorem full_support_small_completion_zero_reads_false
    {M : Finset K} (five : M.card=5) (D : K[X]) (mon : D.Monic)
    (Ddeg : D.natDegree=5) (root : ∀ x∈M,D.eval x=0)
    {a : K} (a0 : a≠0) (ain : a∈M) {z : K→K} {s : ℕ} (hs : 1≤s ∧ s≤2)
    (nz : ∀ x∈M,x≠0 ∧ z x≠0)
    (F : AnchoredDerivativeFamily M a z s)
    (van : ∀ j : ℕ,j<s → (F.liftPoly ((X:K[X])^j)).coeff 4=0) :
    False := by
  let Q := F.derivPoly 1
  have qd : Q.natDegree≤s := F.derivDegree 1 (by simp)
  have read (j : ℕ) (jlt : j<s) (x : K) (hx : x∈M) :
      (F.derivPoly ((X:K[X])^(j+1))).eval x=
        x*(F.derivPoly ((X:K[X])^j)).eval x+(x-a)*x^j := by
    have ca := anchored_family_clock_commutator five D mon Ddeg root F
      (fun y hy=>(nz y hy).1) (X^j)
      (by rw [natDegree_X_pow]; exact jlt.le)
      (by rw [←pow_succ',natDegree_X_pow]; omega) hx
    rw [←pow_succ',van j jlt,zero_mul,sub_zero,eval_pow,eval_X] at ca
    apply mul_left_cancel₀ (nz x hx).2
    linear_combination ca
  have iteration (j : ℕ) (le : j≤s) (x : K) (hx : x∈M) :
      (F.derivPoly ((X:K[X])^j)).eval x=
        x^j*Q.eval x+(j:K)*(x-a)*x^(j-1) := by
    induction j with
    | zero => simp [Q]
    | succ j ih =>
      rw [read j (by omega) x hx,ih (by omega),pow_succ,Nat.cast_succ]
      cases j with
      | zero => simp
      | succ i =>
        simp only [Nat.succ_sub_one,pow_succ]
        ring
  let S := C (s:K)*(X-C a)*X^(s-1)
  have sd : S.natDegree≤s := by
    calc
      _ ≤ (C (s:K)*(X-C a)).natDegree+((X:K[X])^(s-1)).natDegree := natDegree_mul_le
      _ ≤ _ := by
        have cap := natDegree_C_mul_le (s:K) (X-C a)
        rw [natDegree_X_sub_C] at cap
        rw [natDegree_X_pow]
        omega
  have rep : F.derivPoly ((X:K[X])^s)=X^s*Q+S := by
    have qrhs : (X^s*Q+S).natDegree≤4 := by
      apply natDegree_add_le_of_degree_le
      · exact natDegree_mul_le.trans (by rw [natDegree_X_pow]; omega)
      · omega
    apply equal_poly_of_natDegree_lt_finite_grid M
      (by have d := F.derivDegree ((X:K[X])^s) (by rw [natDegree_X_pow]); omega) (by omega)
    intro x hx
    rw [iteration s le_rfl x hx]
    simp only [S,eval_add,eval_mul,eval_pow,eval_X,eval_sub,eval_C]
  have q0 : Q.natDegree=0 := by
    by_cases zq : Q=0
    · simp [zq]
    have id : (X:K[X])^s*Q=F.derivPoly ((X:K[X])^s)-S := by rw [rep,add_sub_cancel_right]
    have cap : ((X:K[X])^s*Q).natDegree≤s := by
      rw [id]
      exact (natDegree_sub_le _ _).trans (max_le (F.derivDegree ((X:K[X])^s)
        (by rw [natDegree_X_pow])) sd)
    rw [natDegree_X_pow_mul s zq] at cap
    omega
  have scalar : Q=C (Q.coeff 0) := eq_C_of_natDegree_eq_zero q0
  apply derive_anchored_eigen_relation M five a0 ain z nz (F.liftPoly 1)
    (F.liftDegree 1 (by simp))
    (by simpa only [pow_zero] using van 0 hs.1) (Q.coeff 0)
  · intro x hx
    simpa only [eval_one,mul_one] using F.liftRead 1 (by simp) x hx
  · intro x hx
    have d := F.derivativeRead 1 (by simp) x hx
    change (((X:K[X])^2*F.liftPoly 1).derivative).eval x=z x*Q.eval x at d
    have e : Q.eval x=Q.coeff 0 := by conv_lhs => rw [scalar,eval_C]
    rwa [e] at d

#print axioms anchored_eigen_shift_ne_zero_false
#print axioms full_support_small_completion_zero_reads_false
end RKResearch.Certified.Graded.ERK12
end
