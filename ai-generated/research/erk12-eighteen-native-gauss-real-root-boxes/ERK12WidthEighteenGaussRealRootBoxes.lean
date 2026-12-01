module
public import ERK12WidthEighteenLegendreSixModel
public import ERK12WidthEighteenGaussOmittedIntervals
public import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open Polynomial
open scoped Classical
noncomputable section

def realGaussLo (i : Fin 6) : ℝ :=
  ((GaussIntervals.root i.val).lo:ℝ)/((GaussIntervals.root i.val).den:ℝ)

def realGaussHi (i : Fin 6) : ℝ :=
  ((GaussIntervals.root i.val).hi:ℝ)/((GaussIntervals.root i.val).den:ℝ)

theorem real_gauss_bracket_order (i : Fin 6) :
    0<realGaussLo i ∧ realGaussLo i<realGaussHi i ∧ realGaussHi i<1 := by
  fin_cases i <;> norm_num [realGaussLo,realGaussHi,GaussIntervals.root,GaussIntervals.floors,GaussIntervals.D]

theorem real_gauss_adjacent_separation (i j : Fin 6) (lt : i<j) :
    realGaussHi i≤realGaussLo j := by
  classical
  change i.val<j.val at lt
  fin_cases i <;> fin_cases j <;> norm_num at lt <;>
    norm_num [realGaussLo,realGaussHi,GaussIntervals.root,GaussIntervals.floors,GaussIntervals.D]

private theorem real_gauss_endpoint_product (i : Fin 6) :
    (minimumLegendreSix ℝ).eval (realGaussLo i)*
      (minimumLegendreSix ℝ).eval (realGaussHi i)<0 := by
  simp only [minimum_legendre_six_eval]
  fin_cases i <;> norm_num [realGaussLo,realGaussHi,GaussIntervals.root,GaussIntervals.floors,GaussIntervals.D]

private theorem real_gauss_root_in_box (i : Fin 6) :
    ∃x : ℝ,realGaussLo i<x ∧ x<realGaussHi i ∧ (minimumLegendreSix ℝ).eval x=0 := by
  let f : ℝ→ℝ := (minimumLegendreSix ℝ).eval
  have ct : Continuous f := by
    change Continuous (fun x : ℝ=>(minimumLegendreSix ℝ).eval x)
    simp_rw [minimum_legendre_six_eval]
    have c6 : Continuous (fun x : ℝ=>924*x^6) := continuous_const.mul (continuous_id.pow 6)
    have c5 : Continuous (fun x : ℝ=>2772*x^5) := continuous_const.mul (continuous_id.pow 5)
    have c4 : Continuous (fun x : ℝ=>3150*x^4) := continuous_const.mul (continuous_id.pow 4)
    have c3 : Continuous (fun x : ℝ=>1680*x^3) := continuous_const.mul (continuous_id.pow 3)
    have c2 : Continuous (fun x : ℝ=>420*x^2) := continuous_const.mul (continuous_id.pow 2)
    have c1 : Continuous (fun x : ℝ=>42*x) := continuous_const.mul continuous_id
    exact ((((((c6.sub c5).add c4).sub c3).add c2).sub c1).add continuous_const)
  have room := (real_gauss_bracket_order i).2.1.le
  have signs : f (realGaussLo i)*f (realGaussHi i)<0 := real_gauss_endpoint_product i
  rcases mul_neg_iff.mp signs with ⟨l,r⟩|⟨l,r⟩
  · obtain ⟨z,inside,zero⟩ := intermediate_value_Ioo' room ct.continuousOn ⟨r,l⟩
    exact ⟨z,inside.1,inside.2,zero⟩
  · obtain ⟨z,inside,zero⟩ := intermediate_value_Ioo room ct.continuousOn ⟨l,r⟩
    exact ⟨z,inside.1,inside.2,zero⟩

/-- All actual real shifted Legendre roots lie in the six exact
rational boxes, one per box. Real-value ordering here is not an
assumption on any tableau's original physical chronology. -/
theorem real_shifted_legendre_six_exact_boxes :
    ∃ z : Fin 6→ℝ,StrictMono z ∧
      (∀ i,realGaussLo i<z i ∧ z i<realGaussHi i ∧ (minimumLegendreSix ℝ).eval (z i)=0) ∧
      ∀ x : ℝ,(minimumLegendreSix ℝ).eval x=0 ↔ ∃ i,z i=x := by
  classical
  choose z lo hi root using real_gauss_root_in_box
  have increasing : StrictMono z := fun i j lt =>
    (hi i).trans ((real_gauss_adjacent_separation i j lt).trans_lt (lo j))
  refine ⟨z,increasing,fun i=>⟨lo i,hi i,root i⟩,fun x=>⟨?_,?_⟩⟩
  · intro xroot
    by_contra absent
    let S := Finset.univ.image z
    have sc : S.card=6 := by
      change (Finset.univ.image z).card=6
      rw [Finset.card_image_of_injective _ increasing.injective,Finset.card_univ,Fintype.card_fin]
    have outside : x∉S := fun hx=>by
      obtain ⟨i,_,he⟩ := Finset.mem_image.mp hx
      exact absent ⟨i,he⟩
    let T := insert x S
    have seven : T.card=7 := by
      change (insert x S).card=7
      rw [Finset.card_insert_of_notMem outside,sc]
    have deg : (minimumLegendreSix ℝ).degree<(T.card:WithBot ℕ) := by
      rw [degree_eq_natDegree minimum_legendre_six_nonzero,seven]
      exact_mod_cast Nat.lt_succ_of_le (minimum_legendre_six_nat_degree_le (K:=ℝ))
    apply minimum_legendre_six_nonzero (K:=ℝ)
    apply eq_zero_of_degree_lt_of_eval_finset_eq_zero T deg
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl|other
    · exact xroot
    · obtain ⟨i,_,eq⟩ := Finset.mem_image.mp other
      rw [←eq]
      exact root i
  · rintro ⟨i,rfl⟩
    exact root i

#print axioms real_shifted_legendre_six_exact_boxes

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
