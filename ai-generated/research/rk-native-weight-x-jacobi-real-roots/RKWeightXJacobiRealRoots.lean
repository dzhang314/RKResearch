module

public import RKWeightXJacobiFive
public import RKWeightXJacobiIntervalTape
public import ERK12WidthEighteenGaussIntervalSound

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-! # Exact real weight-X Jacobi roots and their pair primitives -/
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen
open Polynomial GaussIntervals
open scoped Classical

noncomputable section

def realWeightXJacobiLo (i : Fin 5) : ℝ :=
  ((weightXJacobiBracket i.val).lo:ℝ)/((weightXJacobiBracket i.val).den:ℝ)

def realWeightXJacobiHi (i : Fin 5) : ℝ :=
  ((weightXJacobiBracket i.val).hi:ℝ)/((weightXJacobiBracket i.val).den:ℝ)

private theorem bracket_order (i : Fin 5) :
    0<realWeightXJacobiLo i ∧ realWeightXJacobiLo i<realWeightXJacobiHi i ∧ realWeightXJacobiHi i<1 := by
  fin_cases i <;> norm_num [realWeightXJacobiLo,realWeightXJacobiHi,
    weightXJacobiBracket,weightXJacobiFloors,D]

private theorem bracket_separate (i j : Fin 5) (lt : i < j) :
    realWeightXJacobiHi i≤realWeightXJacobiLo j := by
  change i.val<j.val at lt
  fin_cases i <;> fin_cases j <;> norm_num at lt <;>
    norm_num [realWeightXJacobiLo,realWeightXJacobiHi,weightXJacobiBracket,weightXJacobiFloors,D]

private theorem bracket_signs (i : Fin 5) :
    (weightXJacobiFive ℝ).eval (realWeightXJacobiLo i) *
      (weightXJacobiFive ℝ).eval (realWeightXJacobiHi i)<0 := by
  simp only [weight_x_jacobi_five_eval]
  fin_cases i <;> norm_num [realWeightXJacobiLo,realWeightXJacobiHi,
    weightXJacobiBracket,weightXJacobiFloors,D]

private theorem root_in_bracket (i : Fin 5) :
    ∃ x : ℝ,realWeightXJacobiLo i<x ∧ x<realWeightXJacobiHi i ∧ (weightXJacobiFive ℝ).eval x=0 := by
  let f : ℝ→ℝ := (weightXJacobiFive ℝ).eval
  have ct : Continuous f := by
    change Continuous (fun x : ℝ=>(weightXJacobiFive ℝ).eval x)
    simp_rw [weight_x_jacobi_five_eval]
    have c5 : Continuous (fun x : ℝ=>(462:ℝ)*x^5) := continuous_const.mul (continuous_id.pow 5)
    have c4 : Continuous (fun x : ℝ=>(1260:ℝ)*x^4) := continuous_const.mul (continuous_id.pow 4)
    have c3 : Continuous (fun x : ℝ=>(1260:ℝ)*x^3) := continuous_const.mul (continuous_id.pow 3)
    have c2 : Continuous (fun x : ℝ=>(560:ℝ)*x^2) := continuous_const.mul (continuous_id.pow 2)
    have c1 : Continuous (fun x : ℝ=>(105:ℝ)*x) := continuous_const.mul continuous_id
    exact (((((c5.sub c4).add c3).sub c2).add c1).sub continuous_const)
  have room := (bracket_order i).2.1.le
  have signs : f (realWeightXJacobiLo i)*f (realWeightXJacobiHi i)<0 := bracket_signs i
  rcases mul_neg_iff.mp signs with ⟨l,r⟩|⟨l,r⟩
  · obtain ⟨z,inside,zero⟩ := intermediate_value_Ioo' room ct.continuousOn ⟨r,l⟩
    exact ⟨z,inside.1,inside.2,zero⟩
  · obtain ⟨z,inside,zero⟩ := intermediate_value_Ioo room ct.continuousOn ⟨l,r⟩
    exact ⟨z,inside.1,inside.2,zero⟩

/-- At least five bracketed roots are provided by the intermediate
value theorem. The degree bound proves that these are all the real
roots, with no assumption about the ordering of physical RK stages. -/
theorem real_weight_x_jacobi_five_exact_boxes :
    ∃ z : Fin 5→ℝ, StrictMono z ∧
      (∀ i,realWeightXJacobiLo i<z i ∧ z i<realWeightXJacobiHi i ∧ (weightXJacobiFive ℝ).eval (z i)=0) ∧
      ∀ x : ℝ,(weightXJacobiFive ℝ).eval x=0 ↔ ∃ i,z i=x := by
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
    have nz : weightXJacobiFive ℝ≠0 := by
      intro p0
      have h := congrArg (fun P : ℝ[X]=>P.coeff 5) p0
      rw [weight_x_jacobi_five_top_coeff,coeff_zero] at h
      norm_num at h
    have short : (weightXJacobiFive ℝ).natDegree<T.card := by
      have h := weight_x_jacobi_five_natDegree_le (K:=ℝ)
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
    (lo : realWeightXJacobiLo i<x) (hi : x<realWeightXJacobiHi i) :
    Holds (weightXJacobiBracket i.val) x := by
  have dp : 0<((weightXJacobiBracket i.val).den:ℝ) := by norm_num [weightXJacobiBracket,D]
  refine ⟨dp,?_,?_⟩
  · change ((weightXJacobiBracket i.val).lo:ℝ)/((weightXJacobiBracket i.val).den:ℝ)<x at lo
    simpa only [mul_comm] using ((div_lt_iff₀ dp).mp lo).le
  · change x<((weightXJacobiBracket i.val).hi:ℝ)/((weightXJacobiBracket i.val).den:ℝ) at hi
    simpa only [mul_comm] using ((lt_div_iff₀ dp).mp hi).le

private theorem pair_certificate (j a b : Fin 5) :
    intervalExcludesZero (weightXJacobiPairPrimitive j.val a.val b.val)=true := by
  have cases : j.val=0 ∨ j.val=1 ∨ j.val=2 ∨ j.val=3 ∨ j.val=4 := by
    have := j.isLt
    omega
  have h : weightXJacobiTargetCheck j.val := by
    rcases cases with e|e|e|e|e
    · rw [e]; exact weight_x_jacobi_rows_0
    · rw [e]; exact weight_x_jacobi_rows_1
    · rw [e]; exact weight_x_jacobi_rows_2
    · rw [e]; exact weight_x_jacobi_rows_3
    · rw [e]; exact weight_x_jacobi_rows_4
  have ha := List.all_eq_true.mp h.2 a.val (List.mem_range.mpr a.isLt)
  exact List.all_eq_true.mp ha b.val (List.mem_range.mpr b.isLt)

private theorem primitive_pair_normalized (a b x : ℝ) :
    60*(primitive (X*((X-C a)*(X-C b)))).eval x =
      x^2*(30*(a*b)-20*((a+b)*x)+15*(x*x)) := by
  have poly : X*((X-C a)*(X-C b)) =
      monomial 1 (a*b)-monomial 2 (a+b)+monomial 3 1 := by
    simp only [← C_mul_X_pow_eq_monomial,map_mul,map_add,map_one,pow_one,one_mul]
    ring
  rw [poly,map_add,map_sub,eval_add,eval_sub]
  norm_num [primitive_monomial,eval_monomial]
  ring

/-- The first primitive of the quadratic root pair is nonzero at
every real weight-X Jacobi root, by the exact normalized tape. -/
theorem real_weight_x_jacobi_pair_first_primitive_ne_zero {a b x : ℝ}
    (ha : (weightXJacobiFive ℝ).eval a=0)
    (hb : (weightXJacobiFive ℝ).eval b=0)
    (hx : (weightXJacobiFive ℝ).eval x=0) :
    (primitive (X*((X-C a)*(X-C b)))).eval x≠0 := by
  obtain ⟨z,_,boxes,roots⟩ := real_weight_x_jacobi_five_exact_boxes
  obtain ⟨ia,rfl⟩ := (roots a).mp ha
  obtain ⟨ib,rfl⟩ := (roots b).mp hb
  obtain ⟨ix,rfl⟩ := (roots x).mp hx
  have box (i : Fin 5) : Holds (weightXJacobiBracket i.val) (z i) :=
    bracket_holds (boxes i).1 (boxes i).2.1
  let q := 30*(z ia*z ib)-20*((z ia+z ib)*z ix)+15*(z ix*z ix)
  let T := weightXJacobiPairPrimitive ix.val ia.val ib.val
  have bound : Holds T q := by
    have h := add_holds
      (add_holds (mul_holds (point_holds 30) (mul_holds (box ia) (box ib)))
        (neg_holds (mul_holds (point_holds 20) (mul_holds (add_holds (box ia) (box ib)) (box ix)))))
      (mul_holds (point_holds 15) (mul_holds (box ix) (box ix)))
    simpa only [T,q,weightXJacobiPairPrimitive,pairMomentTape,Int.cast_ofNat,sub_eq_add_neg] using h
  have test : 0<T.lo ∨ T.hi<0 := of_decide_eq_true (pair_certificate ix ia ib)
  have qn : q≠0 := by
    intro e
    have l : (T.lo:ℝ)≤0 := by simpa only [e,mul_zero] using bound.lower
    have h : (0:ℝ)≤T.hi := by simpa only [e,mul_zero] using bound.upper
    have L : T.lo≤0 := by exact_mod_cast l
    have H : 0≤T.hi := by exact_mod_cast h
    omega
  have xn : z ix≠0 := Ne.symm (ne_of_lt ((bracket_order ix).1.trans (boxes ix).1))
  intro e
  have hm := primitive_pair_normalized (z ia) (z ib) (z ix)
  rw [e,mul_zero] at hm
  exact mul_ne_zero (pow_ne_zero 2 xn) qn hm.symm

#print axioms real_weight_x_jacobi_five_exact_boxes
#print axioms real_weight_x_jacobi_pair_first_primitive_ne_zero

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
