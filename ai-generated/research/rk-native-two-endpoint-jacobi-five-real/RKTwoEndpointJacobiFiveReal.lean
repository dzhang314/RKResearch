module

public import RKTwoEndpointWeightJacobi
public import RKTwoEndpointJacobiFiveTape
public import ERK12WidthEighteenGaussIntervalSound

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

/-! # Exact real X(1-X)-Jacobi root family and pair determinant -/
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen
open Polynomial GaussIntervals
open scoped Classical

noncomputable section

def realTwoEndpointJacobiLo (i : Fin 5) : ℝ :=
  ((twoEndpointBracket i.val).lo:ℝ)/((twoEndpointBracket i.val).den:ℝ)

def realTwoEndpointJacobiHi (i : Fin 5) : ℝ :=
  ((twoEndpointBracket i.val).hi:ℝ)/((twoEndpointBracket i.val).den:ℝ)

private theorem bracket_order (i : Fin 5) :
    0<realTwoEndpointJacobiLo i ∧ realTwoEndpointJacobiLo i<realTwoEndpointJacobiHi i ∧ realTwoEndpointJacobiHi i<1 := by
  fin_cases i <;> norm_num [realTwoEndpointJacobiLo,realTwoEndpointJacobiHi,
    twoEndpointBracket,twoEndpointFloors,D]

private theorem bracket_separate (i j : Fin 5) (lt : i < j) :
    realTwoEndpointJacobiHi i≤realTwoEndpointJacobiLo j := by
  change i.val<j.val at lt
  fin_cases i <;> fin_cases j <;> norm_num at lt <;>
    norm_num [realTwoEndpointJacobiLo,realTwoEndpointJacobiHi,twoEndpointBracket,twoEndpointFloors,D]

private theorem bracket_signs (i : Fin 5) :
    (twoEndpointJacobiFive ℝ).eval (realTwoEndpointJacobiLo i) *
      (twoEndpointJacobiFive ℝ).eval (realTwoEndpointJacobiHi i)<0 := by
  simp only [two_endpoint_jacobi_five_eval]
  fin_cases i <;> norm_num [realTwoEndpointJacobiLo,realTwoEndpointJacobiHi,
    twoEndpointBracket,twoEndpointFloors,D]

private theorem root_in_bracket (i : Fin 5) :
    ∃ x : ℝ,realTwoEndpointJacobiLo i<x ∧ x<realTwoEndpointJacobiHi i ∧ (twoEndpointJacobiFive ℝ).eval x=0 := by
  let f : ℝ→ℝ := (twoEndpointJacobiFive ℝ).eval
  have ct : Continuous f := by
    change Continuous (fun x : ℝ=>(twoEndpointJacobiFive ℝ).eval x)
    simp_rw [two_endpoint_jacobi_five_eval]
    have c5 : Continuous (fun x : ℝ=>(132:ℝ)*x^5) := continuous_const.mul (continuous_id.pow 5)
    have c4 : Continuous (fun x : ℝ=>(330:ℝ)*x^4) := continuous_const.mul (continuous_id.pow 4)
    have c3 : Continuous (fun x : ℝ=>(300:ℝ)*x^3) := continuous_const.mul (continuous_id.pow 3)
    have c2 : Continuous (fun x : ℝ=>(120:ℝ)*x^2) := continuous_const.mul (continuous_id.pow 2)
    have c1 : Continuous (fun x : ℝ=>(20:ℝ)*x) := continuous_const.mul continuous_id
    exact (((((c5.sub c4).add c3).sub c2).add c1).sub continuous_const)
  have room := (bracket_order i).2.1.le
  have signs : f (realTwoEndpointJacobiLo i)*f (realTwoEndpointJacobiHi i)<0 := bracket_signs i
  rcases mul_neg_iff.mp signs with ⟨l,r⟩|⟨l,r⟩
  · obtain ⟨z,inside,zero⟩ := intermediate_value_Ioo' room ct.continuousOn ⟨r,l⟩
    exact ⟨z,inside.1,inside.2,zero⟩
  · obtain ⟨z,inside,zero⟩ := intermediate_value_Ioo room ct.continuousOn ⟨l,r⟩
    exact ⟨z,inside.1,inside.2,zero⟩

/-- At least five bracketed roots are provided by the intermediate
value theorem. The degree bound proves that these are all the real
roots, with no assumption about the ordering of physical RK stages. -/
theorem real_two_endpoint_jacobi_five_exact_boxes :
    ∃ z : Fin 5→ℝ, StrictMono z ∧
      (∀ i,realTwoEndpointJacobiLo i<z i ∧ z i<realTwoEndpointJacobiHi i ∧ (twoEndpointJacobiFive ℝ).eval (z i)=0) ∧
      ∀ x : ℝ,(twoEndpointJacobiFive ℝ).eval x=0 ↔ ∃ i,z i=x := by
  classical
  choose z lo hi roots using root_in_bracket
  have increasing : StrictMono z := fun i j lt=>(hi i).trans ((bracket_separate i j lt).trans_lt (lo j))
  refine ⟨z,increasing,fun i=>⟨lo i,hi i,roots i⟩,fun x=>⟨?_,?_⟩⟩
  · intro xr
    by_contra absent
    let S := Finset.univ.image z
    have five : S.card=5 := by
      change (Finset.univ.image z).card=5
      rw [Finset.card_image_of_injective _ increasing.injective,Finset.card_univ,Fintype.card_fin]
    have outside : x∉S := fun hx=>by
      obtain ⟨i,_,he⟩ := Finset.mem_image.mp hx
      exact absent ⟨i,he⟩
    let T := insert x S
    have six : T.card=6 := by
      change (insert x S).card=6
      rw [Finset.card_insert_of_notMem outside,five]
    have nz : twoEndpointJacobiFive ℝ≠0 := by
      intro p0
      have h := congrArg (fun P : ℝ[X]=>P.coeff 5) p0
      rw [two_endpoint_jacobi_five_top_coeff,coeff_zero] at h
      norm_num at h
    have short : (twoEndpointJacobiFive ℝ).natDegree<T.card := by
      have h := two_endpoint_jacobi_five_natDegree_le (K:=ℝ)
      omega
    apply nz
    apply eq_zero_of_degree_lt_of_eval_finset_eq_zero T
      (degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr short))
    intro a h
    rcases Finset.mem_insert.mp h with rfl|other
    · exact xr
    · obtain ⟨i,_,eq⟩ := Finset.mem_image.mp other
      rw [←eq]
      exact roots i
  · rintro ⟨i,rfl⟩
    exact roots i

private theorem bracket_holds {i : Fin 5} {x : ℝ}
    (lo : realTwoEndpointJacobiLo i<x) (hi : x<realTwoEndpointJacobiHi i) :
    Holds (twoEndpointBracket i.val) x := by
  have dp : 0<((twoEndpointBracket i.val).den:ℝ) := by norm_num [twoEndpointBracket,D]
  refine ⟨dp,?_,?_⟩
  · change ((twoEndpointBracket i.val).lo:ℝ)/((twoEndpointBracket i.val).den:ℝ)<x at lo
    simpa only [mul_comm] using ((div_lt_iff₀ dp).mp lo).le
  · change x<((twoEndpointBracket i.val).hi:ℝ)/((twoEndpointBracket i.val).den:ℝ) at hi
    simpa only [mul_comm] using ((lt_div_iff₀ dp).mp hi).le

private theorem pairMomentTape_holds {a b x : I} {α β ξ : ℝ}
    (ha : Holds a α) (hb : Holds b β) (hx : Holds x ξ) (r t v : Int) :
    Holds (pairMomentTape a b x r t v)
      ((r:ℝ)*(α*β)-(t:ℝ)*((α+β)*ξ)+(v:ℝ)*(ξ*ξ)) := by
  have h := add_holds (add_holds (mul_holds (point_holds r) (mul_holds ha hb))
      (neg_holds (mul_holds (point_holds t) (mul_holds (add_holds ha hb) hx))))
    (mul_holds (point_holds v) (mul_holds hx hx))
  simpa only [pairMomentTape,sub_eq_add_neg] using h

private theorem intervalExcludesZero_sound {z : I} {x : ℝ} (h : Holds z x)
    (ok : intervalExcludesZero z=true) : x≠0 := by
  intro eq
  have hi : (z.lo:ℝ)≤0 := by simpa only [eq,mul_zero] using h.lower
  have lo : (0:ℝ)≤z.hi := by simpa only [eq,mul_zero] using h.upper
  have z1 : z.lo≤0 := by exact_mod_cast hi
  have z2 : 0≤z.hi := by exact_mod_cast lo
  have h' : 0<z.lo ∨ z.hi<0 := of_decide_eq_true ok
  omega

private theorem twoEndpointPairDet_valid (j a b : Fin 5) :
    intervalExcludesZero (twoEndpointPairDet j.val a.val b.val)=true := by
  have cases : j.val=0 ∨ j.val=1 ∨ j.val=2 ∨ j.val=3 ∨ j.val=4 := by
    have := j.isLt
    omega
  have h : twoEndpointTargetCheck j.val := by
    rcases cases with e|e|e|e|e
    · rw [e]; exact two_endpoint_rows_0
    · rw [e]; exact two_endpoint_rows_1
    · rw [e]; exact two_endpoint_rows_2
    · rw [e]; exact two_endpoint_rows_3
    · rw [e]; exact two_endpoint_rows_4
  have ha := List.all_eq_true.mp h.2 a.val (List.mem_range.mpr a.isLt)
  exact List.all_eq_true.mp ha b.val (List.mem_range.mpr b.isLt)

private def pairNormalOne (a b x : ℝ) : ℝ := 30*(a*b)-20*((a+b)*x)+15*(x*x)
private def pairNormalTwo (a b x : ℝ) : ℝ := 20*(a*b)-15*((a+b)*x)+12*(x*x)
private def pairNormalThree (a b x : ℝ) : ℝ := 15*(a*b)-12*((a+b)*x)+10*(x*x)

private theorem actual_pair_normal_det_ne_zero {a b x : ℝ}
    (ha : (twoEndpointJacobiFive ℝ).eval a=0)
    (hb : (twoEndpointJacobiFive ℝ).eval b=0)
    (hx : (twoEndpointJacobiFive ℝ).eval x=0) :
    pairNormalOne a b x*pairNormalThree a b x-pairNormalTwo a b x*pairNormalTwo a b x≠0 := by
  obtain ⟨z,_,boxes,roots⟩ := real_two_endpoint_jacobi_five_exact_boxes
  obtain ⟨ia,rfl⟩ := (roots a).mp ha
  obtain ⟨ib,rfl⟩ := (roots b).mp hb
  obtain ⟨ix,rfl⟩ := (roots x).mp hx
  have bound (i : Fin 5) : Holds (twoEndpointBracket i.val) (z i) :=
    bracket_holds (boxes i).1 (boxes i).2.1
  have m₁ : Holds (pairMomentTape (twoEndpointBracket ia.val) (twoEndpointBracket ib.val) (twoEndpointBracket ix.val) 30 20 15)
      (pairNormalOne (z ia) (z ib) (z ix)) := by
    simpa only [pairNormalOne,Int.cast_ofNat] using
      pairMomentTape_holds (bound ia) (bound ib) (bound ix) 30 20 15
  have m₂ : Holds (pairMomentTape (twoEndpointBracket ia.val) (twoEndpointBracket ib.val) (twoEndpointBracket ix.val) 20 15 12)
      (pairNormalTwo (z ia) (z ib) (z ix)) := by
    simpa only [pairNormalTwo,Int.cast_ofNat] using
      pairMomentTape_holds (bound ia) (bound ib) (bound ix) 20 15 12
  have m₃ : Holds (pairMomentTape (twoEndpointBracket ia.val) (twoEndpointBracket ib.val) (twoEndpointBracket ix.val) 15 12 10)
      (pairNormalThree (z ia) (z ib) (z ix)) := by
    simpa only [pairNormalThree,Int.cast_ofNat] using
      pairMomentTape_holds (bound ia) (bound ib) (bound ix) 15 12 10
  apply intervalExcludesZero_sound _ (twoEndpointPairDet_valid ix ia ib)
  simpa only [twoEndpointPairDet,sub_eq_add_neg] using
    add_holds (mul_holds m₁ m₃) (neg_holds (mul_holds m₂ m₂))

private theorem primitive_pair_monomial_expansion (a b x : ℝ) (k : ℕ) :
    (primitive (X^k*((X-C a)*(X-C b)))).eval x =
      (a*b/((k+1:ℕ):ℝ))*x^(k+1) -
      ((a+b)/((k+2:ℕ):ℝ))*x^(k+2) + (1/((k+3:ℕ):ℝ))*x^(k+3) := by
  have poly : X^k*((X-C a)*(X-C b)) =
      monomial k (a*b)-monomial (k+1) (a+b)+monomial (k+2) 1 := by
    simp only [← C_mul_X_pow_eq_monomial,map_mul,map_add,map_one,pow_succ,one_mul]
    ring
  rw [poly,map_add,map_sub,eval_add,eval_sub]
  simp only [primitive_monomial,eval_monomial]

/-- The first two affine tests on a complementary two-root
weight X(1-X) Jacobi hull have independent moment rows at every real Jacobi
clock. This is an exact finite interval proof, including repeated
choices of roots. -/
theorem real_two_endpoint_jacobi_pair_primitive_det_ne_zero
    {a b x : ℝ}
    (ha : (twoEndpointJacobiFive ℝ).eval a=0)
    (hb : (twoEndpointJacobiFive ℝ).eval b=0)
    (hx : (twoEndpointJacobiFive ℝ).eval x=0) :
    let V := (X-C a)*(X-C b)
    let m₁ := (primitive (X*V)).eval x
    let m₂ := (primitive (X^2*V)).eval x
    let m₃ := (primitive (X^3*V)).eval x
    m₁*m₃-m₂^2≠0 := by
  dsimp only
  have nx : x≠0 := by intro z; rw [z,two_endpoint_jacobi_five_eval] at hx; norm_num at hx
  have e₁ := primitive_pair_monomial_expansion a b x 1
  have e₂ := primitive_pair_monomial_expansion a b x 2
  have e₃ := primitive_pair_monomial_expansion a b x 3
  intro eq
  rw [pow_one] at e₁
  rw [e₁,e₂,e₃] at eq
  apply (actual_pair_normal_det_ne_zero ha hb hx)
  apply (mul_eq_zero.mp ?_).resolve_left (pow_ne_zero 6 nx)
  norm_num at eq
  unfold pairNormalOne pairNormalTwo pairNormalThree
  linear_combination 3600*eq

#print axioms real_two_endpoint_jacobi_five_exact_boxes
#print axioms real_two_endpoint_jacobi_pair_primitive_det_ne_zero

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
