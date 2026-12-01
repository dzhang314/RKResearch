module
public import ERK12NativeOneFreeShiftedLift
public import ERK12NativeFixedCompletionJacobi
public import ERK12NativeTwoFreeCardinalColumns
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12
open Polynomial CardinalPair
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [CharZero K]

/-- A two-input one-free scalar gate, using only the original
forward primitive. The free input is supported at gamma; its
paid primitive coefficient B is explicitly nonzero. The true
shift a need not avoid zero, one, or an unrelated fixed clock. -/
theorem one_free_two_paid_inputs_false
    (M : Finset K) (five : M.card=5) (roots : ∀ x ∈ M,originalLobattoClockD x=0)
    {γ : K} (γM : γ ∈ M) (a : K)
    (f g : K[X]) (fd : f.natDegree ≤ 5) (gd : g.natDegree ≤ 5)
    (f0 : f.eval 0=0) (g0 : g.eval 0=0)
    (flive : ∀ x ∈ M,x ≠ γ→f.eval x ≠ 0)
    (gfree : ∀ x ∈ M,x ≠ γ→g.eval x=0)
    (A B : K) (B0 : B ≠ 0)
    (paidF : ∀ x ∈ M,x ≠ γ→(primitive f).eval x=A*(x-a)*f.eval x)
    (paidG : ∀ x ∈ M,x ≠ γ→(primitive g).eval x=B*(x-a)*f.eval x) : False := by
  let S := M.erase γ
  let D := fixedCompletionD (K:=K)
  let T := finiteClockFactors S
  let E := ((X:K[X])^2)*T
  let p := oneFreeBasisDerivative T
  let V := oneFreeShiftedLift D T γ a
  have four : S.card=4 := by
    change (M.erase γ).card=4
    rw [Finset.card_erase_of_mem γM,five]
  have neNode (x : K) (hx : x ∈ M) : x ≠ 0 ∧ x ≠ 1 := by
    refine ⟨original_fixed_root_nonzero (roots x hx),?_⟩
    intro one
    have eq := roots x hx
    rw [one] at eq
    norm_num [originalLobattoClockD] at eq
  have γ0 := (neNode γ γM).1
  have γ1 := (neNode γ γM).2
  have within (x : K) (hx : x ∈ S) : x ∈ M ∧ x ≠ γ :=
    ⟨Finset.mem_of_mem_erase hx,Finset.ne_of_mem_erase hx⟩
  have nx (x : K) (hx : x ∈ S) : x ≠ 0 := (neNode x (within x hx).1).1
  have root (x : K) (hx : x ∈ M) : D.eval x=0 :=
    (fixed_completion_D_is_original_root x).mpr (roots x hx)
  have drep : D=(X-C γ)*T := by
    have h := monic_quintic_eq_full_clock_factors M five D fixed_completion_D_monic
      fixed_completion_D_degree root
    have f := finite_clock_factors_insert S (show γ ∉ S from by simp [S])
    have e : insert γ S=M := Finset.insert_erase γM
    rw [e] at f
    exact h.trans f
  have T4 : T.natDegree=4 := (finite_clock_factors_degree S).trans four
  have vd : V.natDegree ≤ 6 ∧ V.eval 0=0 ∧ V.derivative.eval 0=0 :=
    one_free_shifted_lift_anchored γ0 drep fixed_completion_D_degree.le T4.le
  let h := f-(A/B) • g
  have hd : h.natDegree ≤ 5 :=
    (natDegree_sub_le _ _).trans (max_le fd ((natDegree_smul_le _ _).trans gd))
  have h0 : h.eval 0=0 := by simp [h,eval_sub,eval_smul,f0,g0]
  have firstOff (x : K) (hx : x ∈ S) : (primitive h).eval x=0 := by
    obtain ⟨xm,xγ⟩ := within x hx
    simp only [h,map_sub,map_smul,eval_sub,eval_smul,smul_eq_mul,paidF x xm xγ,paidG x xm xγ]
    field_simp [B0]
    <;> ring
  have first0 : (primitive h).eval 0=0 := by rw [←coeff_zero_eq_eval_zero,primitive_coeff_zero]
  have firstD0 : (primitive h).derivative.eval 0=0 := by rw [derivative_of_reviewed_primitive,h0]
  obtain ⟨k,first⟩ := four_model_double_anchor_line S four nx (primitive h)
    (primitive_natDegree_le hd) first0 firstD0 firstOff
  have firstD : h=C k*p := by
    have read := congrArg (fun F : K[X]=>F.derivative) first
    simpa only [derivative_of_reviewed_primitive,derivative_mul,derivative_C,zero_mul,zero_add,
      oneFreeBasisDerivative,p,T] using read
  have fvalue (x : K) (hx : x ∈ S) : f.eval x=k*p.eval x := by
    have e := congrArg (fun F : K[X]=>F.eval x) firstD
    simp only [h,eval_sub,eval_smul,smul_eq_mul,gfree x (within x hx).1 (within x hx).2,mul_zero,
      sub_zero,eval_mul,eval_C] at e
    exact e
  have k0 : k ≠ 0 := by
    intro no
    obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0<S.card by rw [four]; decide)
    have eq := fvalue x hx
    rw [no,zero_mul] at eq
    exact flive x (within x hx).1 (within x hx).2 eq
  let L := primitive g-C (B*k)*V
  have Ld : L.natDegree ≤ 6 := (natDegree_sub_le _ _).trans
    (max_le (primitive_natDegree_le gd) ((natDegree_C_mul_le _ _).trans vd.1))
  have L0 : L.eval 0=0 := by
    have j0 : (primitive g).eval 0=0 := by rw [←coeff_zero_eq_eval_zero,primitive_coeff_zero]
    simp only [L,eval_sub,eval_mul,eval_C,j0,vd.2.1,mul_zero,sub_self]
  have Ld0 : L.derivative.eval 0=0 := by
    simp only [L,derivative_sub,derivative_mul,derivative_C,zero_mul,zero_add,
      derivative_of_reviewed_primitive,eval_sub,eval_mul,eval_C,g0,vd.2.2,mul_zero,sub_self]
  have Loff (x : K) (hx : x ∈ S) : L.eval x=0 := by
    obtain ⟨xm,xγ⟩ := within x hx
    have e : V.eval x=(x-a)*p.eval x := one_free_shifted_lift_same_grid_read D T γ a x (root x xm)
    simp only [L,eval_sub,eval_mul,eval_C,paidG x xm xγ,fvalue x hx,e]
    ring
  obtain ⟨m,last⟩ := four_model_double_anchor_line S four nx L Ld L0 Ld0 Loff
  have lastD : g-C (B*k)*V.derivative=C m*p := by
    have e := congrArg (fun F : K[X]=>F.derivative) last
    simpa only [L,derivative_sub,derivative_mul,derivative_C,zero_mul,zero_add,
      derivative_of_reviewed_primitive,p,oneFreeBasisDerivative,T] using e
  apply anchored_free_two_poles_not_constant S four.ge (a:=a) (k:=(-m)/(B*k)-(3-2*a/γ)) γ1
    (fun x hx=>⟨(neNode x (within x hx).1).2,(within x hx).2⟩)
  intro x hx
  obtain ⟨xm,xγ⟩ := within x hx
  have modelFixed := root x xm
  obtain ⟨px,readV⟩ := one_free_shifted_lift_pole_read (a:=a) γ0 drep
    (finite_clock_factors_eval_zero S hx) (nx x hx) (neNode x xm).2 xγ
    (fixed_completion_D_simple x modelFixed) (fixed_completion_Jacobi_read x modelFixed)
  have p0 : p.eval x ≠ 0 := px
  have rv : V.derivative.eval x=
      (3-2*a/γ+(x-a)*(2/(1-x)-2/(x-γ)))*p.eval x := readV
  have e := congrArg (fun F : K[X]=>F.eval x) lastD
  simp only [eval_sub,eval_mul,eval_C,gfree x xm xγ,rv] at e
  have ratio : 3-2*a/γ+(x-a)*(2/(1-x)-2/(x-γ))=(-m)/(B*k) := by
    apply (eq_div_iff (mul_ne_zero B0 k0)).mpr
    apply mul_right_cancel₀ p0
    linear_combination -e
  linear_combination ratio

#print axioms one_free_two_paid_inputs_false
end
end RKResearch.Certified.Graded.ERK12
end
