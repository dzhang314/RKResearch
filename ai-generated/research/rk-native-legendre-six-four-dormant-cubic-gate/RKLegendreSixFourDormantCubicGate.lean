module

public import RKLegendreSixDegreeSevenDivision
public import RKGaussTwoRootPrimitiveDetReal

import Mathlib.Tactic.LinearCombination

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen
open Polynomial RKCert.Endpoint
open scoped Classical

noncomputable section

/-- There are exactly six distinct real roots of shifted Legendre
six, and its polynomial equals the scalar 924 times their monic hull. -/
theorem real_legendre_six_nodal_hull :
    ∃ S : Finset ℝ, S.card=6 ∧
      (∀ x : ℝ,x∈S ↔ (minimumLegendreSix ℝ).eval x=0) ∧
      minimumLegendreSix ℝ=C 924*nodalHull S := by
  classical
  obtain ⟨z,inc,_,root⟩ := real_shifted_legendre_six_exact_boxes
  let S := Finset.univ.image z
  have six : S.card=6 := by
    change (Finset.univ.image z).card=6
    rw [Finset.card_image_of_injective _ inc.injective,Finset.card_univ,Fintype.card_fin]
  have entry (x : ℝ) : x∈S ↔ (minimumLegendreSix ℝ).eval x=0 := by
    rw [root]
    simp only [S,Finset.mem_image,Finset.mem_univ,true_and]
  let P := minimumLegendreSix ℝ
  let Q := C (924:ℝ)*nodalHull S
  have qd : Q.natDegree≤6 := (natDegree_C_mul_le _ _).trans (by rw [natDegree_nodalHull,six])
  have lc : (nodalHull S).coeff 6=1 := by
    rw [←show (nodalHull S).natDegree=6 by rw [natDegree_nodalHull,six],coeff_natDegree]
    exact (monic_nodalHull S).leadingCoeff
  have qTop : Q.coeff 6=924 := by
    change (C (924:ℝ)*nodalHull S).coeff 6=924
    rw [coeff_C_mul,lc,mul_one]
  have pTop : P.coeff 6=924 := minimum_legendre_six_top_coeff
  have pd : P.natDegree≤6 := minimum_legendre_six_nat_degree_le
  have remainder : (P-Q).natDegree≤5 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro n h
    by_cases e : n=6
    · rw [e,coeff_sub,pTop,qTop,sub_self]
    · rw [coeff_sub,coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree<n),
        coeff_eq_zero_of_natDegree_lt (by omega : Q.natDegree<n),sub_zero]
  have short : (P-Q).natDegree < S.card := by omega
  refine ⟨S,six,entry,sub_eq_zero.mp ?_⟩
  apply eq_zero_of_degree_lt_of_eval_finset_eq_zero S
    (degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr short))
  intro x hx
  rw [eval_sub,show P.eval x=0 from (entry x).mp hx]
  change 0-(C (924:ℝ)*nodalHull S).eval x=0
  rw [eval_mul,nodalHull_eval_of_mem hx,mul_zero,sub_zero]

/-- A genuine nonzero cubic profile with a dormant hull of four
real shifted-Legendre roots cannot have both forward primitive
marks zero at any of its dormant clocks. -/
theorem real_four_dormant_cubic_marks_false
    (T : Finset ℝ) (four : T.card=4) {P : ℝ[X]} (pn : P≠0) (pd : P.natDegree≤3)
    (unit : ∀ k : Fin 5,(primitive (X^k.val*(P*nodalHull T))).eval 1=0)
    (roots : ∀ x∈T,(minimumLegendreSix ℝ).eval x=0)
    {x : ℝ} (hx : x∈T)
    (first : (primitive (X*P)).eval x=0)
    (second : (primitive (X^2*P)).eval x=0) : False := by
  classical
  have size : (P*nodalHull T).natDegree≤7 := natDegree_mul_le_of_le pd
    (by rw [natDegree_nodalHull,four] : (nodalHull T).natDegree≤4)
  have z : (P*nodalHull T).eval x=0 := by rw [eval_mul,nodalHull_eval_of_mem hx,mul_zero]
  obtain ⟨Q,qd,division⟩ := degree_seven_unit_moments_legendre_affine size unit z (roots x hx)
  obtain ⟨S,six,entry,legendre⟩ := real_legendre_six_nodal_hull
  have inside : T⊆S := fun y hy=>(entry y).mpr (roots y hy)
  let E := S\T
  have two : E.card=2 := by
    change (S\T).card=2
    rw [Finset.card_sdiff_of_subset inside,six,four]
  obtain ⟨a,b,ne,eq⟩ := Finset.card_eq_two.mp two
  have ina : a∈E := by rw [eq]; simp
  have inb : b∈E := by rw [eq]; simp
  have ra : (minimumLegendreSix ℝ).eval a=0 := (entry a).mp (Finset.mem_sdiff.mp ina).1
  have rb : (minimumLegendreSix ℝ).eval b=0 := (entry b).mp (Finset.mem_sdiff.mp inb).1
  let V : ℝ[X] := (X-C a)*(X-C b)
  have ve : nodalHull E=V := by
    rw [eq,nodalHull,Finset.prod_insert (by simp [ne]),Finset.prod_singleton]
  have joined : E∪T=S := Finset.sdiff_union_of_subset inside
  have apart : Disjoint E T := Finset.sdiff_disjoint
  have etc : nodalHull S=nodalHull E*nodalHull T := by
    rw [←joined,nodalHull,Finset.prod_union apart] <;> rfl
  let B := C (924:ℝ)*Q
  have bd : B.natDegree≤1 := (natDegree_C_mul_le _ _).trans qd
  have degB : B.degree≤1 := degree_le_natDegree.trans (by exact_mod_cast bd)
  let α := B.coeff 0
  let β := B.coeff 1
  have bForm : B=C α+C β*X :=
    (eq_X_add_C_of_degree_le_one degB).trans (add_comm _ _)
  have fact : P=(C α+C β*X)*V := by
    apply mul_right_cancel₀ (monic_nodalHull T).ne_zero
    calc
      P*nodalHull T=Q*minimumLegendreSix ℝ := division
      _=(B*V)*nodalHull T := by rw [legendre,etc,ve]; dsimp [B]; ring
      _=((C α+C β*X)*V)*nodalHull T := by rw [bForm]
  let m (k : ℕ) : ℝ := (primitive (X^k*V)).eval x
  have linear (k : ℕ) : (primitive (X^k*P)).eval x=α*m k+β*m (k+1) := by
    have e : X^k*P=C α*(X^k*V)+C β*(X^(k+1)*V) := by rw [fact,pow_succ]; ring
    simp only [e,m,map_add,eval_add,←Polynomial.smul_eq_C_mul,map_smul,eval_smul,smul_eq_mul]
  have f : α*m 1+β*m 2=0 := by rw [←linear 1,pow_one]; exact first
  have s : α*m 2+β*m 3=0 := by rw [←linear 2]; exact second
  have det : m 1*m 3-(m 2)^2≠0 := by
    simpa only [m,V,pow_one] using real_legendre_pair_primitive_moment_det_ne_zero ra rb (roots x hx)
  have a0 : α=0 := (mul_eq_zero.mp (show α*(m 1*m 3-(m 2)^2)=0 by
    linear_combination m 3*f-m 2*s)).resolve_right det
  have b0 : β=0 := (mul_eq_zero.mp (show β*(m 1*m 3-(m 2)^2)=0 by
    linear_combination m 1*s-m 2*f)).resolve_right det
  exact pn (by rw [fact,a0,b0,map_zero,zero_mul,add_zero,zero_mul])

#print axioms real_legendre_six_nodal_hull
#print axioms real_four_dormant_cubic_marks_false

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
