module

public import ERK12WeightXCubicPrimitiveShape
public import ERK12WeightXCubicProjectionIdentities
public import ERK12WeightXCubicBezout
public import ERK12WeightXJacobiMonic
public import RKCert.NodalPrimitive

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-! # A cubic divisor gate for two paid weight-X forward primitives -/
namespace RKResearch.Certified.Graded.ERK12.WeightXCubic
open Polynomial RKCert.Endpoint
open scoped Classical

noncomputable section
variable {K : Type*} [Field K] [CharZero K]

/-- The divisibility hypothesis replaces any requirement that the cubic
have three distinct roots in the coefficient field. Around the omitted
node, cancellation shows the cubic divides the divided difference.
Consequently its degree-two remainder vanishes identically. -/
theorem weight_x_monic_cubic_divisor_false {P Q : K[X]} {x : K}
    (pm : P.Monic) (pd : P.natDegree=3)
    (qm : Q.Monic) (qd : Q.natDegree=6) (xn : x≠0)
    (div : (X-C x)*P∣Q)
    (paid : ∀ k≤4,(primitive (X^(k+1)*Q)).eval 1=0)
    (one : (primitive (X*P)).eval x=0)
    (two : (primitive (X^2*P)).eval x=0) : False := by
  letI : Infinite K := Infinite.of_injective (fun n : ℕ=>(n:K)) Nat.cast_injective
  let u := P.coeff 2
  have shape : P=cubPolynomial x u := weight_x_monic_cubic_shape pm pd xn one two
  obtain ⟨τ,pencil⟩ := weight_x_monic_six_pencil qm qd paid
  obtain ⟨L,ql⟩ := div
  have root : (1716:K)⁻¹*j6 x+τ*j5 x=0 := by
    rw [←pencil x,ql]
    simp
  let D : K[X] := monomial 0 (mC0 x)+monomial 1 (mC1 x)+monomial 2 (mC2 x)+
    monomial 3 (mC3 x)+monomial 4 (mC4 x)+monomial 5 (mC5 x)
  have evD (z : K) : D.eval z=wxDifference x z := by
    simp only [D,wxDifference,eval_add,eval_monomial,pow_zero,pow_one,mul_one]
  have transport : (X-C x)*D=C (1716*j5 x)*Q := by
    apply Polynomial.funext
    intro z
    rw [eval_mul,eval_sub,eval_X,eval_C,evD,weight_x_divided_difference,eval_mul,eval_C,pencil z]
    linear_combination -(1716:K)*j5 z*root
  have divD : P∣D := by
    refine ⟨C (1716*j5 x)*L,mul_left_cancel₀ (X_sub_C_ne_zero x) ?_⟩
    rw [transport,ql]
    ring
  let M : K[X] := monomial 0 (multi0 x u)+monomial 1 (multi1 x u)+monomial 2 (multi2 x)
  let R : K[X] := monomial 2 ((78/5:K)*e0 x u)+monomial 1 ((13/25:K)*e1 x u)+
    monomial 0 ((13/25:K)*e2 x u)
  have identity : D=P*M+R := by
    apply Polynomial.funext
    intro z
    rw [evD,eval_add,eval_mul,shape,cub_polynomial_eval]
    simpa only [M,R,eval_add,eval_monomial,pow_zero,pow_one,mul_one,add_assoc] using
      (weight_x_cubic_evaluated_residual x u z)
  have rdegree : R.natDegree≤2 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro n hn
    have a : (2:ℕ)≠n := by omega
    have b : (1:ℕ)≠n := by omega
    have c : (0:ℕ)≠n := by omega
    simp only [R,coeff_add,coeff_monomial_apply,a,b,c,if_false,zero_add]
  have rest : D-P*M=R := by rw [identity]; ring
  have divR : P∣R := by
    rw [←rest]
    exact dvd_sub divD (dvd_mul_right P M)
  have zero : R=0 := eq_zero_of_dvd_of_natDegree_lt divR (by omega)
  have z₂ : (78/5:K)*e0 x u=0 := by
    simpa [R,coeff_monomial_apply] using congrArg (fun p : K[X]=>p.coeff 2) zero
  have z₁ : (13/25:K)*e1 x u=0 := by
    simpa [R,coeff_monomial_apply] using congrArg (fun p : K[X]=>p.coeff 1) zero
  have z₀ : (13/25:K)*e2 x u=0 := by
    simpa [R,coeff_monomial_apply] using congrArg (fun p : K[X]=>p.coeff 0) zero
  obtain ⟨f,g⟩ := weight_x_project_of_zero_rows xn (weight_x_j5_of_pencil_root_ne_zero root)
    ((mul_eq_zero.mp z₂).resolve_left (by norm_num))
    ((mul_eq_zero.mp z₁).resolve_left (by norm_num))
    ((mul_eq_zero.mp z₀).resolve_left (by norm_num))
  exact weight_x_projected_no_common_root f g

private theorem nodal_split {S : Finset K} {x : K} (mem : x∈S) :
    nodalHull S=(X-C x)*nodalHull (S.erase x) := by
  let T := S.erase x
  have recov : insert x T=S := Finset.insert_erase mem
  conv_lhs => rw [←recov,nodalHull,Finset.prod_insert (by simp [T])]
  rfl

/-- Four distinct dormant nodes including zero and five true moments
leave no cubic whose first two weighted primitives vanish at another
dormant node. No real-root assumption is made: the trace itself need
not split, or even have a root, in the coefficient field. -/
theorem weight_x_four_dormant_cubic_false (T : Finset K) (four : T.card=4) (origin : 0∈T)
    {P : K[X]} (degree : P.natDegree=3)
    (paid : ∀ k≤4,(primitive (X^k*(P*nodalHull T))).eval 1=0)
    {x : K} (hx : x∈T) (xn : x≠0)
    (one : (primitive (X*P)).eval x=0)
    (two : (primitive (X^2*P)).eval x=0) : False := by
  let D := T.erase 0
  have dc : D.card=3 := by
    change (T.erase 0).card=3
    rw [Finset.card_erase_of_mem origin,four]
  have xd : x∈D := Finset.mem_erase.mpr ⟨xn,hx⟩
  have Tsplit : nodalHull T=X*nodalHull D := by simpa [D] using nodal_split origin
  have pn : P≠0 := by intro eq; rw [eq,natDegree_zero] at degree; omega
  let a := P.leadingCoeff⁻¹
  have an : a≠0 := inv_ne_zero (leadingCoeff_ne_zero.mpr pn)
  let V := C a*P
  have vm : V.Monic := monic_C_mul_of_mul_leadingCoeff_eq_one
    (inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr pn))
  have vd : V.natDegree=3 := (natDegree_C_mul an).trans degree
  let Q := V*nodalHull D
  have qm : Q.Monic := vm.mul (monic_nodalHull D)
  have qd : Q.natDegree=6 := by
    change (V*nodalHull D).natDegree=6
    rw [natDegree_mul vm.ne_zero (monic_nodalHull D).ne_zero,vd,natDegree_nodalHull,dc]
  have div : (X-C x)*V∣Q := by
    refine ⟨nodalHull (D.erase x),?_⟩
    change V*nodalHull D=(X-C x)*V*nodalHull (D.erase x)
    rw [nodal_split xd]
    ring
  have moments (k : ℕ) (hk : k≤4) : (primitive (X^(k+1)*Q)).eval 1=0 := by
    have e : X^(k+1)*Q=C a*(X^k*(P*nodalHull T)) := by
      rw [Tsplit,pow_succ]
      simp only [Q,V]
      ring
    rw [e,←smul_eq_C_mul,map_smul,eval_smul,paid k hk,smul_zero]
  have scale (k : ℕ) (zero : (primitive (X^k*P)).eval x=0) :
      (primitive (X^k*V)).eval x=0 := by
    have e : X^k*V=C a*(X^k*P) := by simp only [V]; ring
    rw [e,←smul_eq_C_mul,map_smul,eval_smul,zero,smul_zero]
  have first : (primitive (X*V)).eval x=0 := by
    simpa only [pow_one] using scale 1 (by simpa only [pow_one] using one)
  exact weight_x_monic_cubic_divisor_false vm vd qm qd xn div moments first (scale 2 two)

#print axioms weight_x_monic_cubic_divisor_false
#print axioms weight_x_four_dormant_cubic_false

end
end RKResearch.Certified.Graded.ERK12.WeightXCubic
