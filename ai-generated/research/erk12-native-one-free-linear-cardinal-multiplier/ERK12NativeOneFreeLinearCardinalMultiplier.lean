module
public import ERK12NativeOneFreeLinearJacobiRead
public import ERK12NativeFourModelAnchoredLift
public import ERK12NativeAnchoredDerivativeFamily
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12
open Polynomial CardinalPair
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [CharZero K]

/-- The true free output axis and its paid inverse determine
an affine multiplier of the four old tied model values.
No root or leading degree of this affine polynomial is assumed. -/
theorem paid_free_axis_forces_affine_cauchy_multiplier
    (M : Finset K) (five : M.card=5) {γ : K} (γM : γ ∈ M)
    (x0 : ∀ x ∈ M,x ≠ 0)
    (T : K[X]) (Td : T.natDegree ≤ 4) (Tγ : T.eval γ ≠ 0)
    (rep : fixedCompletionD (K:=K)=(X-C γ)*T)
    (roots : ∀ x ∈ M,x ≠ γ → T.eval x=0)
    (z : K→K) {f Q : K[X]} (fd : f.natDegree ≤ 5) (f0 : f.eval 0=0)
    (Qd : Q.natDegree ≤ 1)
    (paid : ∀ x ∈ M,(primitive f).eval x=(if x=γ then 1 else 0))
    (head : ∀ x ∈ M,x ≠ γ → f.eval x=z x*Q.eval x) :
    ∃ L : K[X],L.natDegree ≤ 1 ∧ ∀ x ∈ M,x ≠ γ →
      L.eval x ≠ 0 ∧ (((X-C γ)*L).eval x)*z x=x^2*(fixedCompletionD (K:=K)).derivative.eval x := by
  let N := γ^2*T.eval γ
  have N0 : N ≠ 0 := mul_ne_zero (pow_ne_zero _ (x0 γ γM)) Tγ
  let U := C N⁻¹*T
  have Ud : U.natDegree ≤ 4 := (natDegree_C_mul_le _ _).trans Td
  have vals (x : K) (xm : x ∈ M) : (primitive f).eval x=x^2*U.eval x := by
    rw [paid x xm]
    by_cases e : x=γ
    · subst x
      simp only [if_pos rfl,U,eval_mul,eval_C]
      change 1=γ^2*((γ^2*T.eval γ)⁻¹*T.eval γ)
      calc
        1 = N*N⁻¹ := (mul_inv_cancel₀ N0).symm
        _ = _ := by dsimp only [N]; ring
    · simp only [if_neg e,U,eval_mul,eval_C,roots x xm e,mul_zero]
  have inv := paid_anchored_primitive_inverse_is_derivative M five x0 fd f0 Ud vals
  let L := C N*Q
  refine ⟨L,(natDegree_C_mul_le _ _).trans Qd,fun x xm xγ=>?_⟩
  have df : f.eval x=N⁻¹*(x^2*T.derivative.eval x) := by
    rw [inv, show (X:K[X])^2*U=C N⁻¹*((X:K[X])^2*T) by dsimp only [U]; ring,
      derivative_C_mul,eval_mul,eval_C,anchored_lift_derivative_eval,roots x xm xγ,
      mul_zero,zero_add]
    ring
  have d1 := quartic_derivative_of_fixed_factor_at_root rep (roots x xm xγ)
  have read : (((X-C γ)*L).eval x)*z x=x^2*(fixedCompletionD (K:=K)).derivative.eval x := by
    rw [d1]
    simp only [L,eval_mul,eval_sub,eval_X,eval_C]
    calc
      _ = (x-γ)*(N*(z x*Q.eval x)) := by ring
      _ = (x-γ)*(N*(N⁻¹*(x^2*T.derivative.eval x))) := by rw [←head x xm xγ,df]
      _ = _ := by rw [←mul_assoc N N⁻¹,mul_inv_cancel₀ N0,one_mul]; ring
  refine ⟨fun zero=>?_,read⟩
  have Droot : (fixedCompletionD (K:=K)).eval x=0 := by
    rw [rep,eval_mul,roots x xm xγ,mul_zero]
  have paid := read
  rw [eval_mul,zero,mul_zero,zero_mul] at paid
  exact mul_ne_zero (pow_ne_zero _ (x0 x xm)) (fixed_completion_D_simple x Droot) paid.symm

#print axioms paid_free_axis_forces_affine_cauchy_multiplier
end
end RKResearch.Certified.Graded.ERK12
end
