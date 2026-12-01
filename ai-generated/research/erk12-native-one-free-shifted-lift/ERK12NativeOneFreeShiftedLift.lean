module
public import ERK12NativeOneFreePoleScalar
public import ERK12NativeFourModelAnchoredLift
public import ERK12NativeAnchoredDerivativeFamily
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12
open Polynomial
open scoped Classical
noncomputable section
variable {K : Type*} [Field K]

def oneFreeBasisDerivative (T : K[X]) : K[X] := (((X:K[X])^2)*T).derivative

def oneFreeShiftedLift (D T : K[X]) (γ a : K) : K[X] :=
  (X-C a)*oneFreeBasisDerivative T-C (2*a/γ)*(X*D)

private theorem one_free_basis_second_at_root
    (T : K[X]) (x : K) (root : T.eval x=0) :
    (oneFreeBasisDerivative T).derivative.eval x=4*x*T.derivative.eval x+x^2*T.derivative.derivative.eval x := by
  simp only [oneFreeBasisDerivative,derivative_mul,derivative_add,derivative_X_pow,
    derivative_C,derivative_X,derivative_one,eval_add,eval_mul,eval_pow,eval_X,eval_C,
    root,zero_mul,mul_zero,add_zero,zero_add,eval_one,one_mul,mul_one]
  norm_num <;> ring

private theorem one_free_basis_second_at_origin (T : K[X]) :
    (oneFreeBasisDerivative T).derivative.eval 0=2*T.eval 0 := by
  simp only [oneFreeBasisDerivative,derivative_mul,derivative_add,derivative_X_pow,
    derivative_C,derivative_X,derivative_one,eval_add,eval_mul,eval_pow,eval_X,eval_C,
    zero_mul,mul_zero,add_zero,zero_add,eval_one,one_mul,mul_one]
  norm_num <;> ring

theorem one_free_shifted_lift_anchored
    {D T : K[X]} {a γ : K} (γ0 : γ ≠ 0) (rep : D=(X-C γ)*T)
    (Dd : D.natDegree ≤ 5) (Td : T.natDegree ≤ 4) :
    (oneFreeShiftedLift D T γ a).natDegree ≤ 6 ∧
      (oneFreeShiftedLift D T γ a).eval 0=0 ∧
      (oneFreeShiftedLift D T γ a).derivative.eval 0=0 := by
  have Pdeg : (oneFreeBasisDerivative T).natDegree ≤ 5 := by
    have e : (((X:K[X])^2)*T).natDegree ≤ 6 :=
      natDegree_mul_le.trans (by rw [natDegree_X_pow]; omega)
    have s := natDegree_derivative_le (((X:K[X])^2)*T)
    exact s.trans (by omega)
  have left : ((X-C a)*oneFreeBasisDerivative T).natDegree ≤ 6 := by
    have cap := natDegree_mul_le (p:=X-C a) (q:=oneFreeBasisDerivative T)
    rw [natDegree_X_sub_C] at cap
    omega
  have right : (C (2*a/γ)*(X*D)).natDegree ≤ 6 := by
    apply (natDegree_C_mul_le _ _).trans
    have cap := natDegree_mul_le (p:=(X:K[X])) (q:=D)
    rw [natDegree_X] at cap
    omega
  have P0 : (oneFreeBasisDerivative T).eval 0=0 := by
    rw [oneFreeBasisDerivative,anchored_lift_derivative_eval,zero_mul]
  have D0 : D.eval 0=(-γ)*T.eval 0 := by rw [rep,eval_mul,eval_sub,eval_X,eval_C,zero_sub]
  refine ⟨(natDegree_sub_le _ _).trans (max_le left right),?_,?_⟩
  · simp only [oneFreeShiftedLift,eval_sub,eval_mul,eval_X,eval_C,P0,mul_zero,zero_mul,sub_self]
  · simp only [oneFreeShiftedLift,derivative_sub,derivative_mul,derivative_X,derivative_C,
      eval_mul,eval_add,eval_sub,eval_X,eval_C,eval_one,one_mul,P0,
      zero_mul,mul_zero,zero_add,add_zero,one_free_basis_second_at_origin,D0]
    field_simp [γ0]
    <;> ring

theorem one_free_shifted_lift_same_grid_read (D T : K[X]) (γ a x : K) (root : D.eval x=0) :
    (oneFreeShiftedLift D T γ a).eval x=(x-a)*(oneFreeBasisDerivative T).eval x := by
  simp only [oneFreeShiftedLift,eval_sub,eval_mul,eval_X,eval_C,root,mul_zero,sub_zero]

/-- The exact off-free-node derivative read of the doubly
anchored shifted lift. Equation is multiplied by the actual
nonzero cardinal derivative, rather than divided by a proposed
formal row value. -/
theorem one_free_shifted_lift_pole_read
    {D T : K[X]} {γ a x : K} (γ0 : γ ≠ 0)
    (rep : D=(X-C γ)*T) (root : T.eval x=0)
    (x0 : x ≠ 0) (x1 : x ≠ 1) (xg : x ≠ γ)
    (simple : D.derivative.eval x ≠ 0)
    (jacobi : x*(1-x)*D.derivative.derivative.eval x+(2-4*x)*D.derivative.eval x=0) :
    (oneFreeBasisDerivative T).eval x ≠ 0 ∧
      (oneFreeShiftedLift D T γ a).derivative.eval x=
        (3-2*a/γ+(x-a)*(2/(1-x)-2/(x-γ)))*(oneFreeBasisDerivative T).eval x := by
  have p : (oneFreeBasisDerivative T).eval x=x^2*T.derivative.eval x := by
    rw [oneFreeBasisDerivative,anchored_lift_derivative_eval,root,mul_zero,zero_add]
    ring
  have d : D.derivative.eval x=(x-γ)*T.derivative.eval x := by
    rw [rep]
    simp only [derivative_mul,derivative_sub,derivative_C,derivative_X,sub_zero,eval_add,
      eval_mul,eval_sub,eval_X,eval_C,eval_one,root,mul_zero,zero_add]
  have d2 : D.derivative.derivative.eval x=2*T.derivative.eval x+(x-γ)*T.derivative.derivative.eval x := by
    rw [rep]
    simp only [derivative_mul,derivative_add,derivative_sub,derivative_C,derivative_X,derivative_one,
      derivative_zero,sub_zero,eval_add,eval_mul,eval_sub,eval_X,eval_C,eval_one,eval_zero,
      one_mul,mul_zero,zero_mul,zero_add,add_zero]
    ring
  have l : T.derivative.eval x ≠ 0 := by
    intro z
    apply simple
    rw [d,z,mul_zero]
  refine ⟨by rw [p]; exact mul_ne_zero (pow_ne_zero 2 x0) l,?_⟩
  have D0 : D.eval x=0 := by rw [rep,eval_mul,root,mul_zero]
  have jc := jacobi
  rw [d,d2] at jc
  have main := anchored_free_shift_pole_read x a γ (T.derivative.eval x)
    (T.derivative.derivative.eval x) x0 (sub_ne_zero.mpr x1.symm) (sub_ne_zero.mpr xg) γ0
    (by simpa only [mul_assoc] using jc)
  calc
    _ = x^2*T.derivative.eval x+(x-a)*(4*x*T.derivative.eval x+
          x^2*T.derivative.derivative.eval x)-(2*a/γ)*x*(x-γ)*T.derivative.eval x := by
      simp only [oneFreeShiftedLift,derivative_sub,derivative_mul,derivative_X,derivative_C,
        eval_add,eval_sub,eval_mul,eval_X,eval_C,eval_one,eval_zero,one_mul,zero_mul,
        mul_zero,sub_zero,add_zero,zero_add,D0,d,p,one_free_basis_second_at_root T x root]
      ring
    _ = _ := by rw [p]; exact main

#print axioms one_free_shifted_lift_anchored
#print axioms one_free_shifted_lift_pole_read
end
end RKResearch.Certified.Graded.ERK12
end
