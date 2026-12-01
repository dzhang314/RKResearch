module
public import ERKNativeFinitePolynomialMultiplier
public import ERKNativeShiftedEulerMonomial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12
open Polynomial
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [CharZero K]

/-- On the four opened model labels, the two-pole affine
multiplier of a one-free linear flag cannot preserve constants
and the clock. The free label gamma and endpoint one both
remain true roots of the resulting shifted Euler polynomial. -/
theorem one_free_linear_two_pole_test_false
    (S : Finset K) (four : S.card=4) (a γ : K) (γ1 : γ ≠ 1)
    (L : K[X]) (Ld : L.natDegree ≤ 1)
    (off : ∀ x ∈ S,x ≠ 1 ∧ x ≠ γ ∧ L.eval x ≠ 0)
    (U V : K[X]) (Ud : U.natDegree ≤ 1) (Vd : V.natDegree ≤ 1)
    (lawU : ∀ x ∈ S,U.eval x=(x-a)*(2/(1-x)-2/(x-γ)-L.derivative.eval x/L.eval x))
    (lawV : ∀ x ∈ S,V.eval x=x*((x-a)*(2/(1-x)-2/(x-γ)-L.derivative.eval x/L.eval x))) :
    False := by
  have xu : ((X:K[X])*U).natDegree ≤ 2 := natDegree_mul_le.trans (by rw [natDegree_X]; omega)
  have vx : V=(X:K[X])*U := by
    apply equal_poly_of_natDegree_lt_finite_grid S (by omega) (by omega)
    intro x hx
    rw [eval_mul,eval_X,lawU x hx,lawV x hx]
  have cst : U.natDegree=0 := by
    by_cases z : U=0
    · rw [z,natDegree_zero]
    rw [vx,natDegree_X_mul z] at Vd
    omega
  let t := U.coeff 0
  have eqU : U=C t := eq_C_of_natDegree_eq_zero cst
  have same (x : K) (hx : x ∈ S) :
      (x-a)*(2/(1-x)-2/(x-γ)-L.derivative.eval x/L.eval x)=t := by
    have r := lawU x hx
    rwa [eqU,eval_C,eq_comm] at r
  let Y : K[X] := (1-X)
  let W : K[X] := X-C γ
  let E : K[X] := C 2*W*L-C 2*Y*L-Y*W*L.derivative
  have Yd : Y.natDegree ≤ 1 := (natDegree_sub_le _ _).trans (by simp [Y])
  have Wd : W.natDegree ≤ 1 := (natDegree_X_sub_C _).le
  have Lprime : L.derivative.natDegree ≤ 0 := (natDegree_derivative_le L).trans (by omega)
  have cw : (C (2:K)*W).natDegree ≤ 1 := (natDegree_C_mul_le _ _).trans Wd
  have cy : (C (2:K)*Y).natDegree ≤ 1 := (natDegree_C_mul_le _ _).trans Yd
  have pw : (C (2:K)*W*L).natDegree ≤ 2 := natDegree_mul_le.trans (Nat.add_le_add cw Ld)
  have py : (C (2:K)*Y*L).natDegree ≤ 2 := natDegree_mul_le.trans (Nat.add_le_add cy Ld)
  have yw : (Y*W).natDegree ≤ 2 := natDegree_mul_le.trans (Nat.add_le_add Yd Wd)
  have dq : (Y*W*L.derivative).natDegree ≤ 2 := natDegree_mul_le.trans (Nat.add_le_add yw Lprime)
  have ed : E.natDegree ≤ 2 := (natDegree_sub_le _ _).trans
    (max_le ((natDegree_sub_le _ _).trans (max_le pw py)) dq)
  have ax : (X-C a).natDegree ≤ 1 := (natDegree_X_sub_C _).le
  have lhs : ((X-C a)*E).natDegree ≤ 3 := natDegree_mul_le_of_le ax ed
  have rhs : (C t*(Y*W*L)).natDegree ≤ 3 := (natDegree_C_mul_le _ _).trans
    (natDegree_mul_le_of_le (natDegree_mul_le_of_le Yd Wd) Ld)
  have pol : (X-C a)*E=C t*(Y*W*L) := by
    apply equal_poly_of_natDegree_lt_finite_grid S (by omega) (by omega)
    intro x hx
    obtain ⟨x1,xγ,ln⟩ := off x hx
    have f1 : 1-x ≠ 0 := sub_ne_zero.mpr x1.symm
    have fg : x-γ ≠ 0 := sub_ne_zero.mpr xγ
    have normalized : (1-x)*(x-γ)*L.eval x*
        ((x-a)*(2/(1-x)-2/(x-γ)-L.derivative.eval x/L.eval x))=
        (x-a)*(2*(x-γ)*L.eval x-2*(1-x)*L.eval x-(1-x)*(x-γ)*L.derivative.eval x) := by
      field_simp [f1,fg,ln] <;> ring
    rw [same x hx] at normalized
    simp only [Y,W,E,eval_mul,eval_sub,eval_C,eval_X,eval_one]
    linear_combination -normalized
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0<S.card by omega)
  have L0 : L ≠ 0 := fun z=> (off x hx).2.2 (by rw [z,eval_zero])
  have Y0 : Y ≠ 0 := by
    intro z
    have e := congrArg (fun Q : K[X]=>Q.eval 0) z
    simpa [Y] using e
  have W0 : W ≠ 0 := X_sub_C_ne_zero _
  let G := Y^2*W^2*L
  have G0 : G ≠ 0 := mul_ne_zero (mul_ne_zero (pow_ne_zero _ Y0) (pow_ne_zero _ W0)) L0
  have g1 : G.eval 1=0 := by
    simp only [G,Y,eval_mul,eval_pow,eval_sub,eval_one,eval_X,sub_self,
      zero_pow (by decide : 2 ≠ 0),zero_mul]
  have gγ : G.eval γ=0 := by
    simp only [G,W,eval_mul,eval_pow,eval_sub,eval_C,eval_X,sub_self,
      zero_pow (by decide : 2 ≠ 0),mul_zero,zero_mul]
  have diff : G.derivative=-(Y*W)*E := by
    dsimp only [G,Y,W,E]
    simp only [derivative_mul,derivative_sq,derivative_sub,derivative_one,derivative_C,
      derivative_X,sub_zero,zero_sub,mul_one]
    ring
  have law : (X-C a)*G.derivative=C (-t)*G := by
    calc
      _ = -(Y*W)*((X-C a)*E) := by rw [diff]; ring
      _ = _ := by rw [pol,map_neg]; dsimp only [G]; ring
  exact γ1 ((root_of_shifted_euler_eq_shift G0 law gγ).trans
    (root_of_shifted_euler_eq_shift G0 law g1).symm)

#print axioms one_free_linear_two_pole_test_false
end
end RKResearch.Certified.Graded.ERK12
end
