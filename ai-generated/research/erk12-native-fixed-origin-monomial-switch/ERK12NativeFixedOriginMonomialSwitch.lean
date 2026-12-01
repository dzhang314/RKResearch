module
public import ERKNativeAnchoredFixedProfilePole
public import ERK12NativeFixedCompletionJacobi
public import ERK12NativeFourModelAnchoredLift
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12
open Polynomial CardinalPair
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [CharZero K]

/-- The least monomial uses a genuine degree-four lift:
Hz/z = 1/x + 132 D'(x) on the fixed monic grid. An affine
fit at four of the five nodes would force the omitted clock
to 15/22, not a root. No modular table or real approximation. -/
theorem fixed_origin_monomial_affine_off_one_false
    (M : Finset K) (five : M.card=5)
    (roots : ∀ x ∈ M,(fixedCompletionD (K:=K)).eval x=0)
    (x0 : ∀ x ∈ M,x ≠ 0) {γ : K} (γM : γ ∈ M)
    {f Q : K[X]} (fd : f.natDegree ≤ 5) (f0 : f.eval 0=0) (Qd : Q.natDegree ≤ 1)
    {k : K} (k0 : k ≠ 0)
    (value : ∀ x ∈ M,(primitive f).eval x=k*x)
    (reads : ∀ x ∈ M,x ≠ γ → f.eval x=(k*x)*Q.eval x) : False := by
  let D := fixedCompletionD (K:=K)
  have D5 : D.natDegree=5 := fixed_completion_D_degree
  have D4 : D.coeff 4=-(5/2:K) := by
    norm_num [D,fixedCompletionD,fixedCompletionLower,coeff_X_pow,coeff_X,coeff_C_mul]
  have D3 : D.coeff 3=(25/11:K) := by
    norm_num [D,fixedCompletionD,fixedCompletionLower,coeff_X_pow,coeff_X,coeff_C_mul]
  have root (x : K) (h : x ∈ M) : D.eval x=0 := roots x h
  have dD : D.derivative.natDegree ≤ 4 :=
    (natDegree_derivative_le D).trans (by rw [D5])
  have lift0 : (1+C (132:K)*D).eval 0=0 := by
    norm_num [D,fixedCompletionD,fixedCompletionLower]
  obtain ⟨U,rep⟩ := dvd_iff_isRoot.mpr (show (1+C (132:K)*D).IsRoot 0 from lift0)
  rw [C_0,sub_zero] at rep
  have cap : U.natDegree ≤ 4 := by
    by_cases uz : U=0
    · simp [uz]
    have n : (1+C (132:K)*D).natDegree ≤ 5 := natDegree_add_le_of_degree_le
      (by simp) ((natDegree_C_mul_le _ _).trans D5.le)
    rw [rep,natDegree_X_mul uz] at n
    omega
  let V := C k*U
  have vd : V.natDegree ≤ 4 := (natDegree_C_mul_le _ _).trans cap
  have repV : (X:K[X])^2*V=C k*(X*(1+C (132:K)*D)) := by
    rw [rep]
    dsimp only [V]
    ring
  have same (x : K) (xm : x ∈ M) : (primitive f).eval x=x^2*V.eval x := by
    have e := congrArg (fun P : K[X]=>P.eval x) repV
    change ((X:K[X])^2*V).eval x=(C k*(X*(1+C (132:K)*D))).eval x at e
    simp only [eval_mul,eval_add,eval_pow,eval_X,eval_C,eval_one,root x xm,mul_zero,add_zero,mul_one] at e
    rw [value x xm,e]
  have inv := paid_anchored_primitive_inverse_is_derivative M five x0 fd f0 vd same
  have literal (x : K) (xm : x ∈ M) (off : x ≠ γ) :
      1+132*x*D.derivative.eval x=x*Q.eval x := by
    have h := reads x xm off
    rw [inv,repV] at h
    simp only [derivative_mul,derivative_C,derivative_one,derivative_X,zero_mul,zero_add,
      mul_zero,add_zero,derivative_add,one_mul,eval_add,eval_mul,eval_X,eval_C,
      eval_one,root x xm] at h
    apply mul_left_cancel₀ k0
    linear_combination h
  let N := 1+C (132:K)*(X*D.derivative-C (5:K)*D)-X*Q
  have XQd : ((X:K[X])*Q).natDegree ≤ 2 :=
    natDegree_mul_le.trans (by rw [natDegree_X]; omega)
  have nq (n : ℕ) (h : 2<n) : (((X:K[X])*Q).coeff n)=0 :=
    coeff_eq_zero_of_natDegree_lt (XQd.trans_lt h)
  have N5 : N.natDegree ≤ 5 := by
    apply (natDegree_sub_le _ _).trans
    apply max_le _ (XQd.trans (by decide))
    apply natDegree_add_le_of_degree_le (by simp)
    apply (natDegree_C_mul_le _ _).trans
    apply (natDegree_sub_le _ _).trans
    apply max_le _ ((natDegree_C_mul_le _ _).trans D5.le)
    exact natDegree_mul_le.trans (by rw [natDegree_X]; omega)
  have hc (n : ℕ) (ng : 2<n) :
      N.coeff n=132*((n:K)*D.coeff n-5*D.coeff n) := by
    have e : ((X:K[X])*D.derivative).coeff n=(n:K)*D.coeff n := by
      cases n with
      | zero => omega
      | succ j => rw [coeff_X_mul,coeff_derivative,Nat.cast_succ,mul_comm]
    dsimp only [N]
    rw [coeff_sub,nq n ng,sub_zero,coeff_add,coeff_one,
      if_neg (by omega : n ≠ 0),zero_add,coeff_C_mul,coeff_sub,coeff_C_mul,e]
  have N4 : N.natDegree ≤ 4 := natDegree_le_iff_coeff_eq_zero.mpr (fun n n4=>by
    by_cases ne : n=5
    · subst n
      rw [hc 5 (by decide)]
      norm_num
    · exact coeff_eq_zero_of_natDegree_lt (by omega))
  have nc4 : N.coeff 4=330 := by rw [hc 4 (by decide),D4]; norm_num
  have nc3 : N.coeff 3=-600 := by rw [hc 3 (by decide),D3]; norm_num
  let S := M.erase γ
  let T := finiteClockFactors S
  have four : S.card=4 := by
    dsimp only [S]
    rw [Finset.card_erase_of_mem γM,five]
  have vanish (x : K) (sx : x ∈ S) : N.eval x=0 := by
    obtain ⟨off,xm⟩ := Finset.mem_erase.mp sx
    simp only [N,eval_sub,eval_add,eval_mul,eval_X,eval_C,eval_one,root x xm]
    linear_combination literal x xm off
  obtain ⟨P,pd,fac⟩ := finite_clock_factors_divide_paid_polynomial S N (s:=0)
    (by simpa only [four,add_zero] using N4) vanish
  have scalar : P=C (P.coeff 0) := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero pd)
  have tc4 : T.coeff 4=1 := by
    rw [←(finite_clock_factors_degree S).trans four,coeff_natDegree,(finite_clock_factors_monic S).leadingCoeff]
  have eqN : N=T*C (P.coeff 0) := fac.trans (congrArg (fun U : K[X]=>T*U) scalar)
  have pc : P.coeff 0=(330:K) := by
    have e := congrArg (fun p : K[X]=>p.coeff 4) eqN
    change N.coeff 4=(T*C (P.coeff 0)).coeff 4 at e
    rw [nc4,mul_comm,coeff_C_mul,tc4,mul_one] at e
    exact e.symm
  have Drep : D=(X-C γ)*T := by
    have all := monic_quintic_eq_full_clock_factors M five D fixed_completion_D_monic D5 roots
    rwa [←Finset.insert_erase γM,finite_clock_factors_insert S (Finset.notMem_erase _ _)] at all
  have c3t : T.coeff 3=γ-(5/2:K) := by
    have e := congrArg (fun p : K[X]=>p.coeff 4) Drep
    change D.coeff 4=((X-C γ)*T).coeff 4 at e
    rw [D4,sub_mul,coeff_sub,coeff_X_mul,coeff_C_mul,tc4,mul_one] at e
    linear_combination -e
  have atγ : γ=(15/22:K) := by
    have e := congrArg (fun p : K[X]=>p.coeff 3) eqN
    change N.coeff 3=(T*C (P.coeff 0)).coeff 3 at e
    rw [nc3,mul_comm,coeff_C_mul,pc,c3t] at e
    linear_combination (-1/330:K)*e
  have root := (fixed_completion_D_is_original_root γ).mp (roots γ γM)
  rw [atγ] at root
  norm_num [originalLobattoClockD] at root

#print axioms fixed_origin_monomial_affine_off_one_false
end
end RKResearch.Certified.Graded.ERK12
end
