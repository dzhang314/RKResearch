module

public import RKWeightXJacobiCubicContactReal

import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-! # Actual quadratic and cubic factors of the weight-X Jacobi five -/
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen
open Polynomial RKCert.Endpoint
open scoped Classical

noncomputable section

private theorem primitive_scale_nonzero {P : ℝ[X]} {s x : ℝ}
    (sn : s≠0) (nonzero : (primitive (X*P)).eval x≠0) :
    (primitive (X*(C s*P))).eval x≠0 := by
  rw [show X*(C s*P)=C s*(X*P) by ring,←smul_eq_C_mul,map_smul,eval_smul,smul_eq_mul]
  exact mul_ne_zero sn nonzero

/-- An actual degree-two or degree-three factor of a nonzero scalar
multiple of the weight-X Jacobi quintic has nonzero first marked
primitive at every true quintic root. -/
theorem real_weight_x_jacobi_small_factor_contact {n : ℕ} (cases : n=2 ∨ n=3)
    {P Q : ℝ[X]} (pd : P.natDegree≤n) (qd : Q.natDegree≤5-n)
    {a x : ℝ} (an : a≠0) (factor : P*Q=C a*weightXJacobiFive ℝ)
    (rootX : (weightXJacobiFive ℝ).eval x=0) :
    (primitive (X*P)).eval x≠0 := by
  have jacobiNonzero : weightXJacobiFive ℝ≠0 := by
    intro zero
    have e := weight_x_jacobi_five_top_coeff (K:=ℝ)
    rw [zero,coeff_zero] at e
    norm_num at e
  have productNonzero : P*Q≠0 := by
    rw [factor]
    exact mul_ne_zero (C_ne_zero.mpr an) jacobiNonzero
  have pn : P≠0 := fun e=>productNonzero (by rw [e,zero_mul])
  have qn : Q≠0 := fun e=>productNonzero (by rw [e,mul_zero])
  obtain ⟨z,increasing,_,grid⟩ := real_weight_x_jacobi_five_exact_boxes
  let G : Finset ℝ := Finset.univ.image z
  let T := G.filter (fun w=>P.eval w=0)
  let S := G.filter (fun w=>Q.eval w=0)
  have G5 : G.card=5 := by
    change (Finset.univ.image z).card=5
    rw [Finset.card_image_of_injective _ increasing.injective,Finset.card_univ,Fintype.card_fin]
  have tRoot (w : ℝ) (hw : w∈T) : (weightXJacobiFive ℝ).eval w=0 := by
    obtain ⟨i,_,e⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hw).1
    exact (grid w).mpr ⟨i,e⟩
  have tCap : T.card≤P.natDegree := by
    by_contra! few
    exact pn (eq_zero_of_natDegree_lt_card_of_eval_eq_zero' P T
      (fun w hw=>(Finset.mem_filter.mp hw).2) few)
  have sCap : S.card≤Q.natDegree := by
    by_contra! few
    exact qn (eq_zero_of_natDegree_lt_card_of_eval_eq_zero' Q S
      (fun w hw=>(Finset.mem_filter.mp hw).2) few)
  have cover : G⊆T∪S := by
    intro w hw
    obtain ⟨i,_,e⟩ := Finset.mem_image.mp hw
    have rootW := (grid w).mpr ⟨i,e⟩
    have ev := congrArg (fun V : ℝ[X]=>V.eval w) factor
    simp only [eval_mul,eval_C,rootW,mul_zero] at ev
    rcases mul_eq_zero.mp ev with pz|qz
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hw,pz⟩))
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hw,qz⟩))
  have sum : G.card≤T.card+S.card := (Finset.card_le_card cover).trans (Finset.card_union_le _ _)
  have nGuard : n≤5 := by rcases cases with e|e <;> omega
  have tc : T.card=n := by omega
  have pdeg : P.natDegree=n := by omega
  have dvd : nodalHull T∣P := by
    unfold nodalHull
    apply Finset.prod_dvd_of_coprime
    · intro i _ j _ ne
      exact isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr ne).isUnit
    · intro w hw
      exact dvd_iff_isRoot.mpr (Finset.mem_filter.mp hw).2
  obtain ⟨V,e⟩ := dvd
  have vn : V≠0 := fun h=>pn (by rw [e,h,mul_zero])
  have vd : V.natDegree≤0 := by
    have d := congrArg Polynomial.natDegree e
    rw [natDegree_mul (monic_nodalHull T).ne_zero vn,natDegree_nodalHull,tc,pdeg] at d
    omega
  have ve := eq_C_of_natDegree_le_zero vd
  have cNonzero : V.coeff 0≠0 := by intro h; exact vn (by rw [ve,h,map_zero])
  have scaled : P=C (V.coeff 0)*nodalHull T := by
    calc
      _=nodalHull T*V := e
      _=nodalHull T*C (V.coeff 0) := congrArg (fun V=>nodalHull T*V) ve
      _=_ := mul_comm _ _
  rw [scaled]
  apply primitive_scale_nonzero cNonzero
  rcases cases with rfl|rfl
  · obtain ⟨u,v,ne,shape⟩ := Finset.card_eq_two.mp tc
    have ru := tRoot u (by rw [shape]; simp)
    have rv := tRoot v (by rw [shape]; simp)
    have un : u∉({v}:Finset ℝ) := by simpa only [Finset.mem_singleton] using ne
    rw [shape,nodalHull,Finset.prod_insert un,Finset.prod_singleton]
    exact real_weight_x_jacobi_pair_first_primitive_ne_zero ru rv rootX
  · obtain ⟨u,v,w,uv,uw,vw,shape⟩ := Finset.card_eq_three.mp tc
    have ru := tRoot u (by rw [shape]; simp)
    have rv := tRoot v (by rw [shape]; simp)
    have rw0 := tRoot w (by rw [shape]; simp)
    have un : u∉({v,w}:Finset ℝ) := by
      simp only [Finset.mem_insert,Finset.mem_singleton,not_or]
      exact ⟨uv,uw⟩
    have vn' : v∉({w}:Finset ℝ) := by simpa only [Finset.mem_singleton] using vw
    rw [shape,nodalHull,Finset.prod_insert un,Finset.prod_insert vn',Finset.prod_singleton]
    simpa only [mul_assoc] using real_weight_x_jacobi_cubic_first_primitive_ne_zero ru rv rw0 rootX

#print axioms real_weight_x_jacobi_small_factor_contact

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
