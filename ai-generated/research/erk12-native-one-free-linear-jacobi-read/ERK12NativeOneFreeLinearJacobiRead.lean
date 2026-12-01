module
public import ERK12NativeFixedCompletionJacobi
public import ERK12NativeOneFreeLinearDeflation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12
open Polynomial CardinalPair
noncomputable section
variable {K : Type*} [Field K] [CharZero K]

theorem quartic_derivative_of_fixed_factor_at_root {T : K[X]} {γ x : K}
    (rep : fixedCompletionD (K:=K)=(X-C γ)*T) (root : T.eval x=0) :
    (fixedCompletionD (K:=K)).derivative.eval x=(x-γ)*T.derivative.eval x := by
  rw [rep]
  simp only [derivative_mul,derivative_sub,derivative_X,derivative_C,sub_zero,
    eval_add,eval_mul,eval_sub,eval_X,eval_C,eval_one,root,mul_zero,zero_add]

theorem quartic_fixed_factor_log_read {T : K[X]} {γ x : K}
    (rep : fixedCompletionD (K:=K)=(X-C γ)*T) (root : T.eval x=0)
    (x0 : x≠0) (x1 : x≠1) (xg : x≠γ) :
    T.derivative.derivative.eval x=
      (-2/x+2/(1-x)-2/(x-γ))*T.derivative.eval x := by
  have D0 : (fixedCompletionD (K:=K)).eval x=0 := by rw [rep,eval_mul,root,mul_zero]
  have d1 := quartic_derivative_of_fixed_factor_at_root rep root
  have d2 : (fixedCompletionD (K:=K)).derivative.derivative.eval x=
      2*T.derivative.eval x+(x-γ)*T.derivative.derivative.eval x := by
    rw [rep]
    simp only [derivative_mul,derivative_add,derivative_sub,derivative_X,derivative_one,
      derivative_C,derivative_zero,sub_zero,eval_add,eval_mul,eval_sub,eval_X,eval_C,eval_one,
      eval_zero,one_mul,mul_zero,zero_mul,zero_add,add_zero]
    ring
  have jac := fixed_completion_Jacobi_read x D0
  rw [d1,d2] at jac
  field_simp [x0,sub_ne_zero.mpr x1.symm,sub_ne_zero.mpr xg]
  linear_combination jac

/-- The quotient correction and the sole unpaid Jacobi scalar
are explicitly separated. This is the off-free-node primitive
read with all denominators known nonzero in the actual grid. -/
theorem one_free_linear_jacobi_paid_inverse
    {L T U P S f : K[X]} {a γ x z : K}
    (x0 : x≠0) (x1 : x≠1) (xg : x≠γ) (L0 : L.eval x≠0)
    (fact : fixedCompletionD (K:=K)=(X-C γ)*T) (root : T.eval x=0)
    (zu : x^2*(x-γ)*U.eval x=z*P.eval x)
    (rz : (((X-C γ)*L).eval x)*z=x^2*(fixedCompletionD (K:=K)).derivative.eval x)
    (div : ((X-C γ)*L)*U=P*T.derivative+T*S)
    (fp : f=(((X:K[X])^2*(X-C γ))*((X-C a)*U-C (U.coeff 3)*T)).derivative) :
    f.eval x=z*((x-a)*P.derivative.eval x+P.eval x+
      (x-a)*(2/(1-x)-2/(x-γ)-L.derivative.eval x/L.eval x)*P.eval x+
      (x-a)*S.eval x-U.coeff 3*((X-C γ)*L).eval x) := by
  let R := (X-C γ)*L
  let ν := x^2*(x-γ)
  let g := -2/x+2/(1-x)-2/(x-γ)
  let ρ := 1/(x-γ)+L.derivative.eval x/L.eval x
  let ψ := 2/x+1/(x-γ)
  have roots := quartic_derivative_of_fixed_factor_at_root fact root
  have Rv : R.eval x=(x-γ)*L.eval x := by simp only [R,eval_mul,eval_sub,eval_X,eval_C]
  have r0 : R.eval x≠0 := by rw [Rv]; exact mul_ne_zero (sub_ne_zero.mpr xg) L0
  have rr : R.eval x*z=ν*T.derivative.eval x := by
    change R.eval x*z=x^2*(fixedCompletionD (K:=K)).derivative.eval x at rz
    rw [roots] at rz
    simpa only [ν,mul_assoc] using rz
  have tu : ν*U.eval x=z*P.eval x := zu
  have Ra : R.derivative.eval x=ρ*R.eval x := by
    rw [Rv]
    simp only [R,ρ,derivative_mul,derivative_sub,derivative_X,derivative_C,sub_zero,
      eval_add,eval_mul,eval_sub,eval_X,eval_C,eval_one,one_mul]
    field_simp [sub_ne_zero.mpr xg,L0]
    <;> ring
  have Tg : T.derivative.derivative.eval x=g*T.derivative.eval x :=
    quartic_fixed_factor_log_read fact root x0 x1 xg
  have divd := congrArg (fun F : K[X]=>F.derivative.eval x) div
  change (R*U).derivative.eval x=(P*T.derivative+T*S).derivative.eval x at divd
  simp only [derivative_mul,derivative_add,eval_add,eval_mul,root,zero_mul,add_zero,Tg] at divd
  have derU : R.eval x*U.derivative.eval x=
      T.derivative.eval x*(P.derivative.eval x+g*P.eval x+S.eval x)-R.derivative.eval x*U.eval x := by
    linear_combination divd
  have shiftedU : ν*U.derivative.eval x=
      z*(P.derivative.eval x+S.eval x+(g-ρ)*P.eval x) := by
    apply mul_left_cancel₀ r0
    rw [Ra] at derU
    linear_combination ν*derU-(P.derivative.eval x+g*P.eval x+S.eval x)*rr-
      ρ*R.eval x*tu
  have dν : 2*x*(x-γ)+x^2=ν*ψ := by
    dsimp only [ν,ψ]
    field_simp [x0,sub_ne_zero.mpr xg]
    <;> ring
  have fcalc : f.eval x=(x-a)*(ν*ψ)*U.eval x+
      ν*(U.eval x+(x-a)*U.derivative.eval x-U.coeff 3*T.derivative.eval x) := by
    rw [fp]
    simp only [derivative_mul,derivative_sub,derivative_X_pow,derivative_X,derivative_C,
      eval_add,eval_mul,eval_sub,eval_X,eval_C,eval_pow,eval_one,sub_zero,root,
      zero_mul,mul_zero,add_zero,zero_add,one_mul,mul_one,Nat.cast_ofNat]
    rw [←dν]
    dsimp only [ν]
    ring
  dsimp only [g,ρ,ψ] at shiftedU fcalc
  change _=z*((x-a)*P.derivative.eval x+P.eval x+
    (x-a)*(2/(1-x)-2/(x-γ)-L.derivative.eval x/L.eval x)*P.eval x+
    (x-a)*S.eval x-U.coeff 3*R.eval x)
  linear_combination fcalc+(x-a)*(2/x+1/(x-γ))*tu+tu+(x-a)*shiftedU+U.coeff 3*rr

#print axioms quartic_fixed_factor_log_read
#print axioms one_free_linear_jacobi_paid_inverse
end
end RKResearch.Certified.Graded.ERK12
end
