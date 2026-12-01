module
public import ERK12WeightXCubicPrimitiveShape
public import ERK12WeightXCubicProjectionIdentities
public import ERK12WeightXCubicBezout
public import ERK12WidthEighteenMinimumLiveTwoPaidCubicGate
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WeightXCubic

open Polynomial RKCert.Endpoint
open scoped Classical
noncomputable section

variable {K : Type*} [Field K] [CharZero K]

private theorem three_coeffs_zero_of_three_roots (T : Finset K) (card : T.card=3)
    (a b c : K) (roots : ∀ z∈T,a*z^2+b*z+c=0) : a=0 ∧ b=0 ∧ c=0 := by
  let P : K[X] := monomial 2 a+monomial 1 b+monomial 0 c
  have d : P.natDegree≤ 2 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro n hn
    have n₂ : (2:ℕ)≠n := by omega
    have n₁ : (1:ℕ)≠n := by omega
    have n₀ : (0:ℕ)≠n := by omega
    simp only [P,coeff_add,coeff_monomial_apply,n₂,n₁,n₀,if_false,zero_add]
  have z : P=0 := by
    apply eq_zero_of_degree_lt_of_eval_finset_eq_zero T
    · rw [card]
      exact degree_le_natDegree.trans_lt (by exact_mod_cast (show P.natDegree< 3 by omega))
    · intro z hz
      simpa only [P,eval_add,eval_monomial,pow_one,pow_zero,mul_one] using roots z hz
  have a0 := congrArg (fun p : K[X]=>p.coeff 2) z
  have b0 := congrArg (fun p : K[X]=>p.coeff 1) z
  have c0 := congrArg (fun p : K[X]=>p.coeff 0) z
  norm_num [P,coeff_monomial_apply] at a0 b0 c0
  exact ⟨a0,b0,c0⟩

/-- Two vanishing primitives of the same monic cubic at a true
nonzero omitted pencil root are incompatible. The pointwise
third-root proof pays every remainder row, not just a root set
projection; no assumption of real sign or sufficient projection. -/
theorem weight_x_cubic_omitted_pencil_false (T : Finset K) (card : T.card=3)
    {x τ : K} (xNe : x≠0) (xOff : x∉T)
    (onRoot : (1716:K)⁻¹*j6 x+τ*j5 x=0)
    (choices : ∀ a∈T,(1716:K)⁻¹*j6 a+τ*j5 a=0)
    (one : (primitive (X*nodalHull T)).eval x=0)
    (two : (primitive (X^2*nodalHull T)).eval x=0) : False := by
  let q := nodalHull T
  let u := q.coeff 2
  have qShape : q=cubPolynomial x u :=
    weight_x_monic_cubic_shape (monic_nodalHull T) ((natDegree_nodalHull T).trans card) xNe one two
  have residues (a : K) (aT : a∈T) :
      (78/5:K)*e0 x u*a^2+(13/25:K)*e1 x u*a+(13/25:K)*e2 x u=0 := by
    have qRoot : q.eval a=0 := nodalHull_eval_of_mem aT
    have cub0 : cubShape x u a=0 := by rwa [qShape,cub_polynomial_eval] at qRoot
    have sep : a≠x := fun e=>xOff (e ▸ aT)
    have cross : j5 x*j6 a-j6 x*j5 a=0 := by
      linear_combination (1716:K)*j5 x*(choices a aT)-(1716:K)*j5 a*onRoot
    have w := weight_x_divided_difference x a
    rw [cross] at w
    have gone : wxDifference x a=0 := (mul_eq_zero.mp w).resolve_left (sub_ne_zero.mpr sep)
    have r := weight_x_cubic_evaluated_residual x u a
    rw [gone,cub0,zero_mul,zero_add] at r
    exact r.symm
  obtain ⟨e₀,e₁,e₂⟩ := three_coeffs_zero_of_three_roots T card _ _ _ residues
  have h₀ : e0 x u=0 := (mul_eq_zero.mp e₀).resolve_left (by norm_num)
  have h₁ : e1 x u=0 := (mul_eq_zero.mp e₁).resolve_left (by norm_num)
  have h₂ : e2 x u=0 := (mul_eq_zero.mp e₂).resolve_left (by norm_num)
  obtain ⟨f,g⟩ := weight_x_project_of_zero_rows xNe (weight_x_j5_of_pencil_root_ne_zero onRoot) h₀ h₁ h₂
  exact weight_x_projected_no_common_root f g

#print axioms weight_x_cubic_omitted_pencil_false

end
end RKResearch.Certified.Graded.ERK12.WeightXCubic
end
