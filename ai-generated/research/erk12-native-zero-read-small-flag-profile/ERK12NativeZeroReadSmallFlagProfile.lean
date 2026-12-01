module
public import ERK12NativeCompletionZeroRead
public import ERKNativeShiftedEulerMonomial
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12
open Polynomial
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [CharZero K]

/-- On five nonzero nodes, the vanishing top-read branch of
a small full-support scalar transition forces a literal shift
at 0 and a single anchored monomial weight. Unlike a completion,
the new clock is allowed to lie outside the model grid. -/
theorem zero_read_small_scalar_flag_profile
    {M : Finset K} (five : M.card=5) (D : K[X]) (mon : D.Monic)
    (Ddeg : D.natDegree=5) (root : ∀ x ∈ M,D.eval x=0)
    {a : K} {z : K→K} {s : ℕ} (hs : 1 ≤ s ∧ s ≤ 2)
    (nz : ∀ x ∈ M,x ≠ 0 ∧ z x ≠ 0)
    (F : AnchoredDerivativeFamily M a z s)
    (van : ∀ j : ℕ,j<s → (F.liftPoly ((X:K[X])^j)).coeff 4=0) :
    a=0 ∧ ∃ k : K,k ≠ 0 ∧ ∃ j : ℕ,1 ≤ j ∧ j ≤ 4 ∧
      ∀ x ∈ M,z x=k*x^j := by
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
  let U := F.liftPoly 1
  let lam : K := Q.coeff 0
  have u4 : U.natDegree ≤ 4 := F.liftDegree 1 (by simp)
  have coeff4 : U.coeff 4=0 := by simpa only [U,pow_zero] using van 0 hs.1
  have u3 : U.natDegree ≤ 3 := natDegree_le_iff_coeff_eq_zero.mpr (fun i hi=>by
    by_cases i4 : i=4
    · rw [i4,coeff4]
    · exact coeff_eq_zero_of_natDegree_lt (by omega))
  have val (x : K) (hx : x ∈ M) : x^2*U.eval x=(x-a)*z x := by
    simpa only [U,eval_one,mul_one] using F.liftRead 1 (by simp) x hx
  have existsOther : ∃ x ∈ M,x ≠ a := by
    by_contra no
    have sub : M⊆({a}:Finset K) := by
      intro x hx
      exact Finset.mem_singleton.mpr (by by_contra off; exact no ⟨x,hx,off⟩)
    have bad := Finset.card_le_card sub
    rw [five,Finset.card_singleton] at bad
    omega
  obtain ⟨x,xM,off⟩ := existsOther
  have U0 : U ≠ 0 := by
    intro zero
    have r := val x xM
    rw [zero,eval_zero,mul_zero] at r
    exact mul_ne_zero (sub_ne_zero.mpr off) (nz x xM).2 r.symm
  let G := C (2:K)*U+X*U.derivative
  have g3 : G.natDegree ≤ 3 := by
    have left : (C (2:K)*U).natDegree ≤ 3 := (natDegree_C_mul_le _ _).trans u3
    have right : ((X:K[X])*U.derivative).natDegree ≤ 3 := by
      have cap := natDegree_mul_le (p:=(X:K[X])) (q:=U.derivative)
      rw [natDegree_X] at cap
      have hd := natDegree_derivative_le U
      omega
    exact natDegree_add_le_of_degree_le left right
  have lb : ((X-C a)*G).natDegree ≤ 4 := by
    apply natDegree_mul_le.trans
    rw [natDegree_X_sub_C]
    omega
  have rb : (C lam*(X*U)).natDegree ≤ 4 := by
    apply (natDegree_C_mul_le _ _).trans
    apply natDegree_mul_le.trans
    rw [natDegree_X]
    omega
  have many : 4<M.card := by rw [five]; decide
  have shape : (X-C a)*G=C lam*(X*U) := by
    apply equal_poly_of_natDegree_lt_finite_grid M (lb.trans_lt many) (rb.trans_lt many)
    intro t ht
    have e := F.derivativeRead 1 (by simp) t ht
    change (((X:K[X])^2*U).derivative).eval t=z t*Q.eval t at e
    have qval : Q.eval t=lam := by conv_lhs => rw [scalar,eval_C]
    rw [qval,anchored_lift_derivative_eval] at e
    have v := val t ht
    simp only [G,eval_add,eval_mul,eval_sub,eval_C,eval_X]
    apply mul_left_cancel₀ (nz t ht).1
    linear_combination (t-a)*e - lam*v
  have az : a=0 := by
    by_contra a0
    exact anchored_eigen_shift_ne_zero_false a0 U0 shape
  have paid : G=C lam*U := by
    apply mul_left_cancel₀ (X_ne_zero : (X:K[X])≠0)
    rw [az,C_0,sub_zero] at shape
    exact shape.trans (by ring)
  have law : (X-C (0:K))*U.derivative=C (lam-2)*U := by
    change C 2*U+X*U.derivative=C lam*U at paid
    rw [C_0,sub_zero,map_sub,sub_mul]
    linear_combination paid
  obtain ⟨upow,_⟩ := shifted_euler_forces_single_power (0:K) (lam-2) U U0 law
  refine ⟨az,U.leadingCoeff,leadingCoeff_ne_zero.mpr U0,U.natDegree+1,by omega,by omega,?_⟩
  intro t ht
  have e := val t ht
  rw [az,sub_zero] at e
  have same : t*U.eval t=z t := by
    apply mul_left_cancel₀ (nz t ht).1
    linear_combination e
  have ev := congrArg (fun Z : K[X]=>Z.eval t) upow
  simp only [eval_mul,eval_C,eval_pow,eval_sub,eval_X,sub_zero] at ev
  rw [←same,ev,pow_succ]
  ring

#print axioms zero_read_small_scalar_flag_profile
end
end RKResearch.Certified.Graded.ERK12
end
