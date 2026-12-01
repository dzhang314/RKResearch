module
public import ERK12NativeOneFreeShiftedLift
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

/-- Doubly anchored interpolant of a pure inverse free-axis read.
The two already paid affine shifts differ by the unshifted read,
so no fresh integration coefficient table is needed. -/
def oneFreeUnshiftedLift (D T : K[X]) (γ : K) : K[X] :=
  oneFreeShiftedLift D T γ 0-oneFreeShiftedLift D T γ 1

theorem one_free_unshifted_lift_anchored
    {D T : K[X]} {γ : K} (γ0 : γ≠0) (rep : D=(X-C γ)*T)
    (Dd : D.natDegree≤5) (Td : T.natDegree≤4) :
    (oneFreeUnshiftedLift D T γ).natDegree≤6 ∧
      (oneFreeUnshiftedLift D T γ).eval 0=0 ∧
      (oneFreeUnshiftedLift D T γ).derivative.eval 0=0 := by
  have a := one_free_shifted_lift_anchored (a:=0) γ0 rep Dd Td
  have b := one_free_shifted_lift_anchored (a:=1) γ0 rep Dd Td
  refine ⟨(natDegree_sub_le _ _).trans (max_le a.1 b.1),?_,?_⟩
  · rw [oneFreeUnshiftedLift,eval_sub,a.2.1,b.2.1,sub_self]
  · rw [oneFreeUnshiftedLift,derivative_sub,eval_sub,a.2.2,b.2.2,sub_self]

theorem one_free_unshifted_lift_keeps_grid
    (D T : K[X]) (γ : K) {x : K} (root : D.eval x=0) :
    (oneFreeUnshiftedLift D T γ).eval x=(oneFreeBasisDerivative T).eval x := by
  rw [oneFreeUnshiftedLift,eval_sub,one_free_shifted_lift_same_grid_read D T γ 0 x root,
    one_free_shifted_lift_same_grid_read D T γ 1 x root]
  ring

/-- Exact off-free read of the second inverse, with the
same verified cardinal derivative as a common nonzero factor. -/
theorem one_free_unshifted_lift_pole_read
    {D T : K[X]} {γ x : K} (γ0 : γ≠0)
    (rep : D=(X-C γ)*T) (root : T.eval x=0)
    (x0 : x≠0) (x1 : x≠1) (xγ : x≠γ) (simple : D.derivative.eval x≠0)
    (jacobi : x*(1-x)*D.derivative.derivative.eval x+(2-4*x)*D.derivative.eval x=0) :
    (oneFreeBasisDerivative T).eval x≠0 ∧
      (oneFreeUnshiftedLift D T γ).derivative.eval x=
        (2/(1-x)-2/(x-γ)+2/γ)*(oneFreeBasisDerivative T).eval x := by
  have a := one_free_shifted_lift_pole_read (a:=0) γ0 rep root x0 x1 xγ simple jacobi
  have b := one_free_shifted_lift_pole_read (a:=1) γ0 rep root x0 x1 xγ simple jacobi
  refine ⟨a.1,?_⟩
  rw [oneFreeUnshiftedLift,derivative_sub,eval_sub,a.2,b.2]
  simp only [mul_zero,zero_div,sub_zero]
  ring

variable [CharZero K]

/-- The unshifted two-pole read is not constant off the free
label. The scale, if any, was paid before using this gate. -/
theorem unshifted_free_two_poles_not_constant
    (S : Finset K) (many : 2<S.card) {γ k : K}
    (γ1 : γ≠1) (off : ∀ x∈S,x≠1 ∧ x≠γ)
    (given : ∀ x∈S,2/(1-x)-2/(x-γ)=k) : False := by
  let F : K[X] := C 2*(X-C γ)-C 2*(1-X)-C k*((1-X)*(X-C γ))
  have d1 : (1-X:K[X]).natDegree≤1 := (natDegree_sub_le _ _).trans (by simp)
  have d2 : ((X:K[X])-C γ).natDegree≤1 := (natDegree_X_sub_C _).le
  have l : (C (2:K)*(X-C γ)-C 2*(1-X)).natDegree≤1 :=
    (natDegree_sub_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans d2)
      ((natDegree_C_mul_le _ _).trans d1))
  have r : (C k*((1-X)*(X-C γ))).natDegree≤2 :=
    (natDegree_C_mul_le _ _).trans (natDegree_mul_le_of_le d1 d2)
  have deg : F.natDegree≤2 := (natDegree_sub_le _ _).trans (max_le (l.trans (by decide : 1≤2)) r)
  have eval (x : K) : F.eval x=2*(x-γ)-2*(1-x)-k*((1-x)*(x-γ)) := by
    simp only [F,eval_sub,eval_mul,eval_C,eval_X,eval_one]
  have z : F=0 := by
    apply equal_poly_of_natDegree_lt_finite_grid S (by omega)
      (by rw [natDegree_zero]; omega)
    intro x xm
    have x1 := sub_ne_zero.mpr (off x xm).1.symm
    have xg := sub_ne_zero.mpr (off x xm).2
    have e : k*((1-x)*(x-γ))=2*(x-γ)-2*(1-x) := by
      rw [←given x xm]
      field_simp [x1,xg]
      <;> ring
    rw [eval,eval_zero,e,sub_self]
  have e := eval (1:K)
  rw [z,eval_zero] at e
  have bad : (2:K)*(1-γ)=0 := by linear_combination -e
  exact mul_ne_zero (by norm_num) (sub_ne_zero.mpr γ1.symm) bad

#print axioms one_free_unshifted_lift_pole_read
#print axioms unshifted_free_two_poles_not_constant
end
end RKResearch.Certified.Graded.ERK12
end
