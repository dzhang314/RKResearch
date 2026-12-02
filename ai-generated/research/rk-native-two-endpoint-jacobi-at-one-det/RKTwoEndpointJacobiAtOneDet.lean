module

public import RKTwoEndpointJacobiFiveReal

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-! # The same real Jacobi pair determinant also excludes target one -/
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen
open Polynomial GaussIntervals
open scoped Classical

noncomputable section

def twoEndpointPairDetAtOne (a b : ℕ) : I :=
  let u := twoEndpointBracket a
  let v := twoEndpointBracket b
  let x := point 1
  let m₁ := pairMomentTape u v x 30 20 15
  let m₂ := pairMomentTape u v x 20 15 12
  let m₃ := pairMomentTape u v x 15 12 10
  add (mul m₁ m₃) (neg (mul m₂ m₂))

theorem two_endpoint_one_tape :
    (List.range 5).all (fun a=>(List.range 5).all (fun b=>
      intervalExcludesZero (twoEndpointPairDetAtOne a b)))=true := by decide

private theorem bracket_at_root {i : Fin 5} {x : ℝ}
    (lo : realTwoEndpointJacobiLo i<x) (hi : x<realTwoEndpointJacobiHi i) :
    Holds (twoEndpointBracket i.val) x := by
  have dp : 0<((twoEndpointBracket i.val).den:ℝ) := by norm_num [twoEndpointBracket,D]
  refine ⟨dp,?_,?_⟩
  · change ((twoEndpointBracket i.val).lo:ℝ)/((twoEndpointBracket i.val).den:ℝ)<x at lo
    simpa only [mul_comm] using ((div_lt_iff₀ dp).mp lo).le
  · change x<((twoEndpointBracket i.val).hi:ℝ)/((twoEndpointBracket i.val).den:ℝ) at hi
    simpa only [mul_comm] using ((lt_div_iff₀ dp).mp hi).le

private theorem moment_bound_at_one {a b : I} {α β : ℝ}
    (ha : Holds a α) (hb : Holds b β) (r t v : ℤ) :
    Holds (pairMomentTape a b (point 1) r t v)
      ((r:ℝ)*(α*β)-(t:ℝ)*(α+β)+(v:ℝ)) := by
  have h := add_holds
    (add_holds (mul_holds (point_holds r) (mul_holds ha hb))
      (neg_holds (mul_holds (point_holds t) (mul_holds (add_holds ha hb) (point_holds 1)))))
    (mul_holds (point_holds v) (mul_holds (point_holds 1) (point_holds 1)))
  simpa only [pairMomentTape,sub_eq_add_neg,Int.cast_one,mul_one] using h

private theorem coefficient_unit_primitive (a b : ℝ) (k : ℕ) :
    (primitive (X^k*((X-C a)*(X-C b)))).eval 1 =
      a*b/((k+1:ℕ):ℝ)-(a+b)/((k+2:ℕ):ℝ)+1/((k+3:ℕ):ℝ) := by
  have poly : X^k*((X-C a)*(X-C b)) =
      monomial k (a*b)-monomial (k+1) (a+b)+monomial (k+2) 1 := by
    simp only [← C_mul_X_pow_eq_monomial,map_mul,map_add,map_one,pow_succ,one_mul]
    ring
  rw [poly,map_add,map_sub,eval_add,eval_sub]
  simp only [primitive_monomial,eval_monomial,one_pow,mul_one]

/-- The original first two weighted primitive rows at the target
one cannot both annihilate a nonzero affine factor of a two-root
Jacobi hull. The node one is not itself assumed to be a Jacobi root. -/
theorem real_two_endpoint_jacobi_pair_unit_primitive_det_ne_zero
    {a b : ℝ} (ha : (twoEndpointJacobiFive ℝ).eval a=0)
    (hb : (twoEndpointJacobiFive ℝ).eval b=0) :
    let V := (X-C a)*(X-C b)
    let m₁ := (primitive (X*V)).eval 1
    let m₂ := (primitive (X^2*V)).eval 1
    let m₃ := (primitive (X^3*V)).eval 1
    m₁*m₃-m₂^2≠0 := by
  obtain ⟨z,_,boxes,roots⟩ := real_two_endpoint_jacobi_five_exact_boxes
  obtain ⟨ia,rfl⟩ := (roots a).mp ha
  obtain ⟨ib,rfl⟩ := (roots b).mp hb
  have bounds (i : Fin 5) : Holds (twoEndpointBracket i.val) (z i) :=
    bracket_at_root (boxes i).1 (boxes i).2.1
  let m₁ := 30*(z ia*z ib)-20*(z ia+z ib)+(15:ℝ)
  let m₂ := 20*(z ia*z ib)-15*(z ia+z ib)+(12:ℝ)
  let m₃ := 15*(z ia*z ib)-12*(z ia+z ib)+(10:ℝ)
  have i₁ : Holds (pairMomentTape (twoEndpointBracket ia.val) (twoEndpointBracket ib.val) (point 1) 30 20 15) m₁ := by
    simpa only [m₁,Int.cast_ofNat] using moment_bound_at_one (bounds ia) (bounds ib) 30 20 15
  have i₂ : Holds (pairMomentTape (twoEndpointBracket ia.val) (twoEndpointBracket ib.val) (point 1) 20 15 12) m₂ := by
    simpa only [m₂,Int.cast_ofNat] using moment_bound_at_one (bounds ia) (bounds ib) 20 15 12
  have i₃ : Holds (pairMomentTape (twoEndpointBracket ia.val) (twoEndpointBracket ib.val) (point 1) 15 12 10) m₃ := by
    simpa only [m₃,Int.cast_ofNat] using moment_bound_at_one (bounds ia) (bounds ib) 15 12 10
  let T := twoEndpointPairDetAtOne ia.val ib.val
  have bound : Holds T (m₁*m₃-m₂^2) := by
    simpa only [T,twoEndpointPairDetAtOne,sub_eq_add_neg,pow_two] using
      add_holds (mul_holds i₁ i₃) (neg_holds (mul_holds i₂ i₂))
  have ha' := List.all_eq_true.mp two_endpoint_one_tape ia.val (List.mem_range.mpr ia.isLt)
  have test : 0<T.lo ∨ T.hi<0 :=
    of_decide_eq_true (List.all_eq_true.mp ha' ib.val (List.mem_range.mpr ib.isLt))
  have n : m₁*m₃-m₂^2≠0 := by
    intro e
    have l : (T.lo:ℝ)≤0 := by simpa only [e,mul_zero] using bound.lower
    have h : (0:ℝ)≤T.hi := by simpa only [e,mul_zero] using bound.upper
    have L : T.lo≤0 := by exact_mod_cast l
    have H : 0≤T.hi := by exact_mod_cast h
    omega
  dsimp only
  have e₁ := coefficient_unit_primitive (z ia) (z ib) 1
  have e₂ := coefficient_unit_primitive (z ia) (z ib) 2
  have e₃ := coefficient_unit_primitive (z ia) (z ib) 3
  rw [pow_one] at e₁
  intro e
  rw [e₁,e₂,e₃] at e
  apply n
  dsimp only [m₁,m₂,m₃]
  norm_num at e
  linear_combination 3600*e

#print axioms two_endpoint_one_tape
#print axioms real_two_endpoint_jacobi_pair_unit_primitive_det_ne_zero

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
