module
public import ERK12NativeAnchoredDerivativeFamily
public import ERK12NativeAnchoredGridPrimitive
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12
open Polynomial
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [CharZero K]

/-- Exact fixed-grid commutator for just two paid inverse reads.
The denominator-free coefficient is the true leading read of
the first double-anchored primitive, not a chosen functional. -/
theorem anchored_paid_inverse_clock_commutator
    (M : Finset K) (five : M.card=5) (x0 : ∀ x∈M,x≠0)
    (D : K[X]) (mon : D.Monic) (dd : D.natDegree=5) (root : ∀ x∈M,D.eval x=0)
    (z : K→K) (f g : K[X]) (fd : f.natDegree≤5) (gd : g.natDegree≤5)
    (f0 : f.eval 0=0) (g0 : g.eval 0=0)
    (old : ∀ x∈M,(primitive f).eval x=z x)
    (new : ∀ x∈M,(primitive g).eval x=x*z x) :
    ∃ h : K,(h=0 → f.natDegree≤4) ∧ ∀ x∈M,
      g.eval x=x*f.eval x+z x-h*(x^2*D.derivative.eval x) := by
  obtain ⟨U,Ud,uf⟩ := reviewed_anchored_quintic_primitive_double_factor f fd f0
  obtain ⟨V,Vd,vg⟩ := reviewed_anchored_quintic_primitive_double_factor g gd g0
  have values (x : K) (xm : x∈M) : V.eval x=x*U.eval x := by
    have fx := old x xm
    have gx := new x xm
    rw [uf,eval_mul,eval_pow,eval_X] at fx
    rw [vg,eval_mul,eval_pow,eval_X,←fx] at gx
    apply mul_left_cancel₀ (pow_ne_zero 2 (x0 x xm))
    exact gx.trans (by ring)
  have rel := five_grid_degree_four_clock_lift M five D mon dd root U V Ud Vd values
  have ff := congrArg (fun P : K[X]=>P.derivative) uf
  have gg := congrArg (fun P : K[X]=>P.derivative) vg
  rw [derivative_of_reviewed_primitive] at ff gg
  refine ⟨U.coeff 4,?_,fun x xm=>?_⟩
  · intro top
    have us : U.natDegree≤3 := natDegree_le_iff_coeff_eq_zero.mpr (fun j hj=>by
      by_cases e : j=4
      · rw [e,top]
      · exact coeff_eq_zero_of_natDegree_lt (by omega))
    have h : (((X:K[X])^2)*U).natDegree≤5 := by
      have degree := natDegree_mul_le (p:=(X:K[X])^2) (q:=U)
      rw [natDegree_X_pow] at degree
      omega
    rw [ff]
    exact (natDegree_derivative_le _).trans (by omega)
  · let H := ((X:K[X])^2)*U
    have hx : H.eval x=z x := by
      change (((X:K[X])^2)*U).eval x=z x
      rw [←uf]
      exact old x xm
    have fRep : f=H.derivative := ff
    have qClock : (X*H).derivative.eval x=z x+x*f.eval x := by
      have step : (X*H).derivative.eval x=H.eval x+x*H.derivative.eval x := by
        simp only [derivative_mul,derivative_X,one_mul,eval_add,eval_mul,eval_X]
      rw [step,hx,←fRep]
    have qRoot : (((X:K[X])^2)*D).derivative.eval x=x^2*D.derivative.eval x := by
      rw [anchored_lift_derivative_eval,root x xm,mul_zero,zero_add]
      ring
    have eq : (X:K[X])^2*V=X*H-C (U.coeff 4)*((X:K[X])^2*D) := by
      rw [rel]
      dsimp only [H]
      ring
    rw [gg,eq,derivative_sub,derivative_C_mul,eval_sub,eval_mul,eval_C,qClock,qRoot,add_comm (z x)]

#print axioms anchored_paid_inverse_clock_commutator
end
end RKResearch.Certified.Graded.ERK12
end
