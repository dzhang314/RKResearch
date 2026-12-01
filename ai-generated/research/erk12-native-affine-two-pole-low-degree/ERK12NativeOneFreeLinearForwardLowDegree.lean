module
public import ERK12NativeAnchoredOneFreeShiftSurjection
public import ERK12NativeOneFreeLinearCardinalMultiplier
public import ERK12NativeOneFreeLinearPoleLowDegree
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12
open Polynomial CardinalPair
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [CharZero K]

/-- On the actual fixed grid, an affine tied head plus one
literal free model cannot advance into its clock-multiplied
room. The four tied slots and the one free slot are all paid
by the forward anchored primitive, without reverse order. The
same previously published inverse reduction is instantiated here
with the independent affine cancellation pole certificate. -/
theorem fixed_one_free_linear_forward_low_degree_false
    (M : Finset K) (five : M.card=5)
    (model : ∀ x ∈ M, originalLobattoClockD x=0)
    {γ a : K} (γM : γ ∈ M) (z : K→K) (zγ : z γ=0)
    (z0 : ∀ x ∈ M,x ≠ γ → z x ≠ 0)
    (forward : ∀ f P : K[X], f.natDegree ≤ 5 → f.eval 0=0 → P.natDegree ≤ 1 →
      (∀ x ∈ M,x ≠ γ → f.eval x=z x*P.eval x) →
      ∃ Q : K[X],Q.natDegree ≤ 1 ∧
        ∀ x ∈ M,x ≠ γ → (primitive f).eval x=(x-a)*z x*Q.eval x) : False := by
  let D := fixedCompletionD (K:=K)
  let S := M.erase γ
  let T := finiteClockFactors S
  have four : S.card=4 := by dsimp only [S]; rw [Finset.card_erase_of_mem γM,five]
  have droot (x : K) (xm : x ∈ M) : D.eval x=0 :=
    (fixed_completion_D_is_original_root x).mpr (model x xm)
  have x01 (x : K) (xm : x ∈ M) : x ≠ 0 ∧ x ≠ 1 := by
    have p := model x xm
    constructor
    · intro h; rw [h] at p; norm_num [originalLobattoClockD] at p
    · intro h; rw [h] at p; norm_num [originalLobattoClockD] at p
  have x0 (x : K) (xm : x ∈ M) : x ≠ 0 := (x01 x xm).1
  have Tγ : T.eval γ≠0 := finite_clock_factors_eval_nonzero S (Finset.notMem_erase _ _)
  have tr (x : K) (xm : x ∈ M) (xγ : x ≠ γ) : T.eval x=0 :=
    finite_clock_factors_eval_zero S (Finset.mem_erase.mpr ⟨xγ,xm⟩)
  have Tm : T.Monic := finite_clock_factors_monic S
  have Td : T.natDegree=4 := (finite_clock_factors_degree S).trans four
  have drep : D=(X-C γ)*T := by
    have paid := monic_quintic_eq_full_clock_factors M five D fixed_completion_D_monic
      fixed_completion_D_degree droot
    rwa [←Finset.insert_erase γM,finite_clock_factors_insert S (Finset.notMem_erase _ _)] at paid
  have onto := anchored_one_free_shift_pays_every_target (a:=a) M five x0 γM z z0 forward
  obtain ⟨f,Q,fd,f0,Qd,freeAxis,head⟩ := onto 0 (by simp) 1
  have fc (x : K) (xm : x ∈ M) : (primitive f).eval x=(if x=γ then 1 else 0) := by
    simpa only [eval_zero,mul_zero] using freeAxis x xm
  obtain ⟨L,Ld,laws⟩ := paid_free_axis_forces_affine_cauchy_multiplier M five γM x0
    T Td.le Tγ drep tr z fd f0 Qd fc head
  let R := (X-C γ)*L
  have Rd : R.natDegree ≤ 2 := natDegree_mul_le_of_le (natDegree_X_sub_C _).le Ld
  let g (x : K) := (x-a)*(2/(1-x)-2/(x-γ)-L.derivative.eval x/L.eval x)
  have preserved (P : K[X]) (Pd : P.natDegree ≤ 1) :
      ∃ H : K[X],H.natDegree ≤ 1 ∧ ∀ x ∈ S,H.eval x=g x*P.eval x := by
    obtain ⟨b,Old,bd,b0,Cd,reads,head⟩ := onto P Pd 0
    have bare (x : K) (xm : x ∈ M) : (primitive b).eval x=(x-a)*z x*P.eval x := by
      by_cases xγ : x=γ
      · subst x
        simpa [zγ] using reads γ xm
      · simpa only [if_neg xγ] using reads x xm
    obtain ⟨U,Ud,owned,form⟩ := one_free_linear_anchored_shift_lift M five γM x0
      T Tm Td tr z zγ P bd b0 bare
    have vanish (x : K) (xs : x ∈ S) : (R*U-P*T.derivative).eval x=0 := by
      obtain ⟨xγ,xm⟩ := Finset.mem_erase.mp xs
      have r := (laws x xm xγ).2
      change R.eval x*z x=x^2*D.derivative.eval x at r
      rw [quartic_derivative_of_fixed_factor_at_root drep (tr x xm xγ)] at r
      have u := owned x xm xγ
      apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 (x0 x xm)) (sub_ne_zero.mpr xγ))
      simp only [eval_mul,eval_sub,mul_zero]
      linear_combination R.eval x*u+P.eval x*r
    obtain ⟨W,divide⟩ := exact_quotient_on_full_monic_grid S T Tm (by omega) (Td.trans four.symm)
      (fun x hx=>tr x (Finset.mem_of_mem_erase hx) (Finset.ne_of_mem_erase hx))
      (R*U-P*T.derivative) vanish
    have factor : R*U=P*T.derivative+T*W := by linear_combination divide
    have degree := (quartic_jacobi_read_residual_degree a Tm Td Rd Ud Pd factor).2
    let A := (X-C a)*P.derivative+P+((X-C a)*W-C (U.coeff 3)*R)
    have P0d : P.derivative.natDegree ≤ 0 := (natDegree_derivative_le P).trans (by omega)
    have Ad : A.natDegree ≤ 1 := natDegree_add_le_of_degree_le
      (natDegree_add_le_of_degree_le (natDegree_mul_le_of_le (natDegree_X_sub_C _).le P0d) Pd)
      degree
    refine ⟨Old-A,(natDegree_sub_le _ _).trans (max_le Cd Ad),fun x xs=>?_⟩
    obtain ⟨xγ,xm⟩ := Finset.mem_erase.mp xs
    have test := one_free_linear_jacobi_paid_inverse (x0 x xm) (x01 x xm).2 xγ
      (laws x xm xγ).1 drep (tr x xm xγ) (owned x xm xγ) (laws x xm xγ).2 factor form
    apply mul_left_cancel₀ (z0 x xm xγ)
    simp only [A,g,eval_add,eval_sub,eval_mul,eval_C,eval_X]
    change b.eval x=z x*((x-a)*P.derivative.eval x+P.eval x+
      (x-a)*(2/(1-x)-2/(x-γ)-L.derivative.eval x/L.eval x)*P.eval x+
      (x-a)*W.eval x-U.coeff 3*R.eval x) at test
    linear_combination test-head x xm xγ
  obtain ⟨V,Vd,vval⟩ := preserved 1 (by simp)
  obtain ⟨W,Wd,wval⟩ := preserved X (by simp)
  exact one_free_linear_two_pole_low_degree_false S four a γ (x01 γ γM).2 L Ld
    (fun x hx=>⟨(x01 x (Finset.mem_of_mem_erase hx)).2,Finset.ne_of_mem_erase hx,
      (laws x (Finset.mem_of_mem_erase hx) (Finset.ne_of_mem_erase hx)).1⟩)
    V W Vd Wd (fun x hx=>by simpa only [g,eval_one,mul_one] using vval x hx)
    (fun x hx=>by simpa only [g,eval_X,mul_comm] using wval x hx)

#print axioms fixed_one_free_linear_forward_low_degree_false
end
end RKResearch.Certified.Graded.ERK12
end
