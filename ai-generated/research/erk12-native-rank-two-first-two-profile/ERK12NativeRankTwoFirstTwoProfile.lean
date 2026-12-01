module
public import ERK12NativeRankTwoProfileReads
public import ERK12NativeZeroReadSmallFlagProfile
public import ERK12NativeNonzeroReadSmallFlagProfile
public import ERK12NativeAnchoredQuinticModelEquality
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12
open Polynomial CardinalPair
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [CharZero K]

omit [CharZero K] in
private theorem affine_clock_equal_of_two_reads (M : Finset K) (five : M.card=5)
    {a b k d : K} (d0 : d≠0) (read : ∀ x∈M,(x-a)*k=(x-b)*d) : a=b := by
  obtain ⟨x,xm⟩ := Finset.card_pos.mp (show 0<M.card by omega)
  obtain ⟨y,ym,yx⟩ := Finset.exists_mem_ne (show 1<M.card by omega) x
  have gap : (y-x)*(k-d)=0 := by linear_combination read y ym-read x xm
  have kd : k=d := sub_eq_zero.mp ((mul_eq_zero.mp gap).resolve_left (sub_ne_zero.mpr yx))
  have hx := read x xm
  rw [kd] at hx
  have main : (b-a)*d=0 := by linear_combination hx
  exact (sub_eq_zero.mp ((mul_eq_zero.mp main).resolve_right d0)).symm

/-- The two first full opened-grid events at head length two
force the physical shifts to be 1 and 7/12 and the common
scalar multiplier to be proportional to X² D′. The one-line
second hypothesis permits interior model completions as well;
they are ruled out only by the resulting exact clocks. -/
theorem fixed_rank_two_first_two_profile
    {M : Finset K} (five : M.card=5)
    (model : ∀ x ∈ M,originalLobattoClockD x=0)
    {a b : K} {z : K→K} (different : b≠a)
    (nz : ∀ x∈M,z x≠0) (F : AnchoredDerivativeFamily M a z 1)
    (ell : K)
    (next : ∀ x∈M,
      (primitive (anchoredGridInput M (fun t=>(t-a)*z t) 1)).eval x=
        ((x-a)*z x)*((x-b)*ell)) :
    a=1 ∧ b=7/12 ∧ ∃ k : K,k≠0 ∧ ∀ x∈M,z x=k*fixedRankTwoWeight x := by
  let D := fixedCompletionD (K:=K)
  have root (x : K) (xm : x ∈ M) : D.eval x=0 :=
    (fixed_completion_D_is_original_root x).mpr (model x xm)
  have nonend (x : K) (xm : x∈M) : x≠0 ∧ x≠1 := by
    have v := model x xm
    constructor
    · intro h
      rw [h] at v
      norm_num [originalLobattoClockD] at v
    · intro h
      rw [h] at v
      norm_num [originalLobattoClockD] at v
  have x0 (x : K) (xm : x ∈ M) : x≠0 := (nonend x xm).1
  have U0 (x : K) (xm : x ∈ M) : fixedRankTwoWeight x≠0 := by
    exact mul_ne_zero (pow_ne_zero _ (x0 x xm)) (fixed_completion_D_simple x (root x xm))
  let V (x : K) := (x-a)*z x
  let G := anchoredGridInput M V (1:K[X])
  have Gread (x : K) (xm : x ∈ M) : G.eval x=V x := by
    simpa only [G,eval_one,mul_one] using anchored_grid_input_val M V (1:K[X]) xm (x0 x xm)
  have Gnext (x : K) (xm : x ∈ M) : (primitive G).eval x=V x*((x-b)*ell) :=
    next x xm
  have compare {P : K[X]} (pd : P.natDegree≤5) (p0 : P.eval 0=0) {k : K} (k0 : k≠0)
      (read : ∀ x∈M,P.eval x=k*V x) (live : ∀ x∈M,V x≠0)
      (rho : K→K) (paid : ∀ x∈M,(primitive P).eval x=P.eval x*rho x) :
      ∀ x∈M,(x-b)*ell=rho x := by
    have e : P=k • G := anchored_quintics_equal_of_five_model_reads M five x0 pd
      ((natDegree_smul_le _ _).trans (anchored_grid_input_degree M five V _))
      p0 (by rw [eval_smul,show G.eval 0=0 from anchored_grid_input_zero M V _,smul_zero])
      (fun x xm=>by rw [read x xm,eval_smul,smul_eq_mul,Gread x xm])
    intro x xm
    apply mul_left_cancel₀ (mul_ne_zero k0 (live x xm))
    have z := paid x xm
    rw [e,map_smul,eval_smul,smul_eq_mul,Gnext x xm] at z
    have rg : (k • G).eval x=k*V x := by rw [eval_smul,smul_eq_mul,Gread x xm]
    rw [rg] at z
    linear_combination z
  by_cases van : (F.liftPoly (1:K[X])).coeff 4=0
  · have all (j : ℕ) (hj : j<1) : (F.liftPoly ((X:K[X])^j)).coeff 4=0 := by
      rw [show j=0 by omega,pow_zero]
      exact van
    obtain ⟨a0,k,k0,j,jp,jd,val⟩ := zero_read_small_scalar_flag_profile five D
      fixed_completion_D_monic fixed_completion_D_degree root
      (by decide : 1≤1 ∧ 1≤2) (fun x xm=>⟨x0 x xm,nz x xm⟩) F all
    have Vlive (x : K) (xm : x∈M) : V x≠0 := by
      change (x-a)*z x≠0
      rw [a0,sub_zero]
      exact mul_ne_zero (x0 x xm) (nz x xm)
    let P := monomial (j+1) k
    have pe (x : K) (xm : x ∈ M) : P.eval x=(1:K)*V x := by
      change (monomial (j+1) k).eval x=1*((x-a)*z x)
      rw [eval_monomial,a0,val x xm,pow_succ,sub_zero,one_mul]
      ring
    let d : K := (((j+1+1:ℕ):K))⁻¹
    have nzD : d≠0 := inv_ne_zero (Nat.cast_ne_zero.mpr (by omega))
    have ratios := compare (P:=P) ((natDegree_monomial_le _).trans (by omega))
      (by change (monomial (j+1) k).eval 0=0; rw [eval_monomial,zero_pow (by omega),mul_zero])
      one_ne_zero pe Vlive (fun x=>(x-0)*d) (fun x _=>by
        change (primitive (monomial (j+1) k)).eval x=(monomial (j+1) k).eval x*((x-0)*d)
        rw [primitive_monomial,eval_monomial,eval_monomial,pow_succ,sub_zero,div_eq_mul_inv]
        dsimp only [d]
        ring)
    exact (different ((affine_clock_equal_of_two_reads M five nzD ratios).trans a0.symm)).elim
  · have top : (F.liftPoly ((X:K[X])^0)).coeff 4≠0 := by simpa only [pow_zero] using van
    obtain ⟨a1,R,Rd,values,k,k0,n,nd,shape⟩ :=
      nonzero_read_small_scalar_flag_profile five D fixed_completion_D_monic
        fixed_completion_D_degree root nonend
        (fun x xm=>fixed_completion_D_simple x (root x xm))
        (fun x xm=>fixed_completion_Jacobi_read x (root x xm))
        (by decide : 1≤1 ∧ 1≤2) nz F 0 (by decide) top
    have one : (1-(X:K[X])).natDegree≤1 :=
      (natDegree_sub_le _ _).trans (max_le (by simp) (by simp))
    have wd : ((1-X:K[X])^2*R).natDegree ≤ 4 :=
      natDegree_mul_le_of_le ((natDegree_pow_le (p:=1-X) (n:=2)).trans (by omega)) Rd
    have ed : (C k*(X-1)^n).natDegree≤4 := by
      have h : (X-(1:K[X])).natDegree≤1 :=
        (natDegree_sub_le _ _).trans (max_le (by simp) (by simp))
      calc
        _ ≤ ((X-1:K[X])^n).natDegree := natDegree_C_mul_le _ _
        _ ≤ n*(X-1:K[X]).natDegree := natDegree_pow_le
        _ ≤ n*1 := Nat.mul_le_mul_left n h
        _ ≤ 4 := by simpa only [Nat.mul_one] using nd
    have equal : (1-X:K[X])^2*R=C k*(X-1)^n :=
      equal_poly_of_natDegree_lt_finite_grid M (by omega) (by omega) (fun x xm=>by
        simpa only [eval_mul,eval_pow,eval_sub,eval_one,eval_X,eval_C] using shape x xm)
    have n2 : 2≤n := by
      by_contra low
      interval_cases n
      · have e := congrArg (fun P : K[X]=>P.eval 1) equal
        simp only [eval_mul,eval_pow,eval_sub,eval_one,eval_X,sub_self,zero_pow (by decide : 2≠0),
          zero_mul,eval_C,pow_zero,mul_one] at e
        exact k0 e.symm
      · have e := congrArg (fun P : K[X]=>P.derivative.eval 1) equal
        simp only [pow_one,derivative_mul,derivative_pow,derivative_sub,
          derivative_one,derivative_X,derivative_C,eval_add,eval_mul,eval_pow,
          eval_sub,eval_one,eval_X,eval_zero,eval_C,sub_self,zero_sub,zero_mul,
          zero_add,Nat.cast_ofNat] at e
        norm_num at e
        exact k0 e.symm
    have normalized (x : K) (xm : x ∈ M) :
        (x-1)^(n-2)*(k*z x)=fixedRankTwoWeight x := by
      have h := shape x xm
      rw [show (1-x)^2=(x-1)^2 by ring,
        show n=2+(n-2) by omega,pow_add] at h
      have r : R.eval x=k*(x-1)^(n-2) := by
        apply mul_left_cancel₀ (pow_ne_zero 2 (sub_ne_zero.mpr (nonend x xm).2))
        linear_combination h
      have rr := values x xm
      change R.eval x*z x=fixedRankTwoWeight x at rr
      rw [r] at rr
      linear_combination rr
    have Vlive (x : K) (xm : x∈M) : V x≠0 := by
      change (x-a)*z x≠0
      rw [a1]
      exact mul_ne_zero (sub_ne_zero.mpr (nonend x xm).2) (nz x xm)
    have cases : n=2 ∨ n=3 ∨ n=4 := by omega
    rcases cases with nn|nn|nn
    · have kn (x : K) (xm : x∈M) : k*z x=fixedRankTwoWeight x := by
        simpa only [nn,Nat.reduceSub,pow_zero,one_mul] using normalized x xm
      have rr := compare (P:=fixedRankTwoInput0 K) (fixed_rank_two_quintic_degree _ _ _ _ _)
        (fixed_rank_two_quintic_origin _ _ _ _ _) k0 (fun x xm=>by
          rw [(fixed_rank_two_profile_reads (model x xm)).1,←kn x xm]
          change (x-1)*(k*z x)=k*((x-a)*z x)
          rw [a1]; ring) Vlive (fun x=>(x-7/12)*(-1/5)) (fun x xm=>by
          have row := fixed_rank_two_profile_reads (model x xm)
          rw [row.2.1,row.1]
          ring)
      refine ⟨a1,affine_clock_equal_of_two_reads M five (by norm_num) rr,k⁻¹,inv_ne_zero k0,?_⟩
      intro x xm
      apply mul_left_cancel₀ k0
      rw [kn x xm,←mul_assoc,mul_inv_cancel₀ k0,one_mul]
    · have rr := compare (P:=fixedRankTwoInput1 K) (fixed_rank_two_quintic_degree _ _ _ _ _)
        (fixed_rank_two_quintic_origin _ _ _ _ _) k0 (fun x xm=>by
          rw [(fixed_rank_two_profile_reads (model x xm)).2.2.1]
          have h := normalized x xm
          simp only [nn,Nat.reduceSub,pow_one] at h
          change fixedRankTwoWeight x=k*((x-a)*z x)
          rw [a1]
          linear_combination -h) Vlive (fun x=>(x-1)*(-1/6)) (fun x xm=>by
          have row := fixed_rank_two_profile_reads (model x xm)
          rw [row.2.2.2.1,row.2.2.1]
          ring)
      exact (different ((affine_clock_equal_of_two_reads M five (by norm_num) rr).trans a1.symm)).elim
    · have rr := compare (P:=fixedRankTwoInput2 K) (fixed_rank_two_quintic_degree _ _ _ _ _)
        (fixed_rank_two_quintic_origin _ _ _ _ _) k0 (fun x xm=>by
          apply mul_left_cancel₀ (sub_ne_zero.mpr (nonend x xm).2)
          rw [(fixed_rank_two_profile_reads (model x xm)).2.2.2.2.1]
          have h := normalized x xm
          simp only [nn,Nat.reduceSub] at h
          change fixedRankTwoWeight x=(x-1)*(k*((x-a)*z x))
          rw [a1]
          linear_combination -h) Vlive (fun x=>(x-1)*(-1/2)) (fun x xm=>by
          have row := fixed_rank_two_profile_reads (model x xm)
          apply mul_left_cancel₀ (sub_ne_zero.mpr (nonend x xm).2)
          rw [row.2.2.2.2.2,←mul_assoc,row.2.2.2.2.1]
          ring)
      exact (different ((affine_clock_equal_of_two_reads M five (by norm_num) rr).trans a1.symm)).elim

#print axioms fixed_rank_two_first_two_profile
end
end RKResearch.Certified.Graded.ERK12
end
