module
public import ERK12NativeCommonConsecutiveOpeningsProfile
public import ERK12NativeOneFreeLinearJacobiRead
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12
open Polynomial CardinalPair
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [CharZero K]

/-- A true inverse-cardinal weight cannot have an anchored
preimage proportional to itself off that free label. Its second
inverse has the fixed nonconstant two-pole ratio. -/
theorem consecutive_openings_cardinal_profile_pole_false
    (M : Finset K) (five : M.card=5) (model : ∀ x∈M,originalLobattoClockD x=0)
    (x0 : ∀ x∈M,x≠0) {γ : K} (γM : γ∈M)
    (z : K→K) (f : K[X]) (fd : f.natDegree≤5) (f0 : f.eval 0=0)
    (fRead : ∀ x∈M,(primitive f).eval x=z x)
    (a : K) (inv : ∀ x∈M,x≠γ → f.eval x=a*z x)
    (k : K) (k0 : k≠0)
    (prof : ∀ x∈M,x≠γ →
      z x=k*(oneFreeBasisDerivative (finiteClockFactors (M.erase γ))).eval x) : False := by
  let S := M.erase γ
  let D := fixedCompletionD (K:=K)
  let T := finiteClockFactors S
  let p := oneFreeBasisDerivative T
  let V := oneFreeUnshiftedLift D T γ
  have four : S.card=4 := by change (M.erase γ).card=4; rw [Finset.card_erase_of_mem γM,five]
  have Td : T.natDegree=4 := (finite_clock_factors_degree S).trans four
  have drep : D=(X-C γ)*T := by
    have f := fixed_completion_D_eq_grid_factors M five model
    have d := finite_clock_factors_insert S (Finset.notMem_erase γ M)
    rw [show insert γ S=M from Finset.insert_erase γM] at d
    exact f.trans d
  have γ0 := x0 γ γM
  have x1 (x : K) (xm : x∈M) : x≠1 := by
    intro eq
    have h := model x xm
    rw [eq] at h
    norm_num [originalLobattoClockD] at h
  have root (x : K) (xm : x∈M) : D.eval x=0 :=
    (fixed_completion_D_is_original_root x).mpr (model x xm)
  have Troot (x : K) (xs : x∈S) : T.eval x=0 :=
    finite_clock_factors_eval_zero S xs
  obtain ⟨Vd,V0,Vd0⟩ := one_free_unshifted_lift_anchored γ0 drep fixed_completion_D_degree.le Td.le
  change V.eval 0=0 at V0
  change V.derivative.eval 0=0 at Vd0
  let L := primitive f-C k*V
  have Ld : L.natDegree≤6 := (natDegree_sub_le _ _).trans
    (max_le (primitive_natDegree_le fd) ((natDegree_C_mul_le _ _).trans Vd))
  have L0 : L.eval 0=0 := by
    have p0 : (primitive f).eval 0=0 := by rw [←coeff_zero_eq_eval_zero,primitive_coeff_zero]
    simp only [L,eval_sub,eval_mul,eval_C,p0,V0,mul_zero,sub_self]
  have L1 : L.derivative.eval 0=0 := by
    simp only [L,derivative_sub,derivative_C_mul,derivative_of_reviewed_primitive,
      eval_sub,eval_mul,eval_C,f0,Vd0,mul_zero,sub_self]
  have vanish (x : K) (xs : x∈S) : L.eval x=0 := by
    obtain ⟨xγ,xm⟩ := Finset.mem_erase.mp xs
    have r : V.eval x=p.eval x := one_free_unshifted_lift_keeps_grid D T γ (root x xm)
    have zRead : z x=k*p.eval x := prof x xm xγ
    simp only [L,eval_sub,eval_mul,eval_C,fRead x xm,zRead,r,sub_self]
  obtain ⟨m,eq⟩ := four_model_double_anchor_line S four
    (fun x xs=>x0 x (Finset.mem_of_mem_erase xs)) L Ld L0 L1 vanish
  have deriv : f-C k*V.derivative=C m*p := by
    have equality := congrArg (fun F : K[X]=>F.derivative) eq
    simpa only [L,derivative_sub,derivative_C_mul,derivative_of_reviewed_primitive,p,oneFreeBasisDerivative,T] using equality
  apply unshifted_free_two_poles_not_constant S (by omega)
    (γ:=γ) (k:=a-m/k-2/γ) (x1 γ γM)
    (fun x xs=>⟨x1 x (Finset.mem_of_mem_erase xs),Finset.ne_of_mem_erase xs⟩)
  intro x xs
  obtain ⟨xγ,xm⟩ := Finset.mem_erase.mp xs
  obtain ⟨px,pr⟩ := one_free_unshifted_lift_pole_read γ0 drep (Troot x xs)
    (x0 x xm) (x1 x xm) xγ (fixed_completion_D_simple x (root x xm))
    (fixed_completion_Jacobi_read x (root x xm))
  change p.eval x≠0 at px
  let u := 2/(1-x)-2/(x-γ)
  change V.derivative.eval x=(u+2/γ)*p.eval x at pr
  have fEq : f.eval x=a*(k*p.eval x) := (inv x xm xγ).trans (by rw [prof x xm xγ])
  have read := congrArg (fun P : K[X]=>P.eval x) deriv
  rw [eval_sub,eval_mul,eval_mul,eval_C,eval_C,fEq,pr] at read
  have res : a*k-k*(u+2/γ)-m=0 := by
    apply (mul_eq_zero.mp (show (a*k-k*(u+2/γ)-m)*p.eval x=0 by linear_combination read)).resolve_right px
  have only : k*(u-(a-m/k-2/γ))=0 := by
    calc
      _ = k*(u+2/γ)-k*a+(m/k)*k := by ring
      _ = _ := by rw [div_mul_cancel₀ m k0]; linear_combination -res
  exact sub_eq_zero.mp ((mul_eq_zero.mp only).resolve_left k0)

#print axioms consecutive_openings_cardinal_profile_pole_false
end
end RKResearch.Certified.Graded.ERK12
end
