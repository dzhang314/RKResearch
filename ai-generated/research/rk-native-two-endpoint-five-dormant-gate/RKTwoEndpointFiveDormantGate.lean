module

public import RKTwoEndpointJacobiDivision
public import RKTwoEndpointJacobiAtOneDet

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

/-! # A five-dormant real hull containing both endpoints cannot pay its forward marks -/
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen
open Polynomial RKCert.Endpoint
open scoped Classical

noncomputable section

/-- There are exactly five distinct real roots of the two-endpoint
Jacobi polynomial, and its polynomial equals the scalar 132 times their monic hull. -/
theorem real_two_endpoint_jacobi_five_nodal_hull :
    ∃ S : Finset ℝ, S.card=5 ∧
      (∀ x : ℝ,x∈S ↔ (twoEndpointJacobiFive ℝ).eval x=0) ∧
      twoEndpointJacobiFive ℝ=C 132*nodalHull S := by
  classical
  obtain ⟨z,inc,_,root⟩ := real_two_endpoint_jacobi_five_exact_boxes
  let S := Finset.univ.image z
  have five : S.card=5 := by
    change (Finset.univ.image z).card=5
    rw [Finset.card_image_of_injective _ inc.injective,Finset.card_univ,Fintype.card_fin]
  have entry (x : ℝ) : x∈S ↔ (twoEndpointJacobiFive ℝ).eval x=0 := by
    rw [root]
    simp only [S,Finset.mem_image,Finset.mem_univ,true_and]
  let P := twoEndpointJacobiFive ℝ
  let Q := C (132:ℝ)*nodalHull S
  have qd : Q.natDegree≤5 := (natDegree_C_mul_le _ _).trans (by rw [natDegree_nodalHull,five])
  have lc : (nodalHull S).coeff 5=1 := by
    rw [←show (nodalHull S).natDegree=5 by rw [natDegree_nodalHull,five],coeff_natDegree]
    exact (monic_nodalHull S).leadingCoeff
  have qTop : Q.coeff 5=132 := by
    change (C (132:ℝ)*nodalHull S).coeff 5=132
    rw [coeff_C_mul,lc,mul_one]
  have pTop : P.coeff 5=132 := two_endpoint_jacobi_five_top_coeff
  have pd : P.natDegree≤5 := two_endpoint_jacobi_five_natDegree_le
  have remainder : (P-Q).natDegree≤4 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro n h
    by_cases e : n=5
    · rw [e,coeff_sub,pTop,qTop,sub_self]
    · rw [coeff_sub,coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree<n),
        coeff_eq_zero_of_natDegree_lt (by omega : Q.natDegree<n),sub_zero]
  have short : (P-Q).natDegree < S.card := by omega
  refine ⟨S,five,entry,sub_eq_zero.mp ?_⟩
  apply eq_zero_of_degree_lt_of_eval_finset_eq_zero S
    (degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr short))
  intro x hx
  rw [eval_sub,show P.eval x=0 from (entry x).mp hx]
  change 0-(C (132:ℝ)*nodalHull S).eval x=0
  rw [eval_mul,nodalHull_eval_of_mem hx,mul_zero,sub_zero]

private theorem hull_split {D : Finset ℝ} {y : ℝ} (hy : y∈D) :
    nodalHull D=(X-C y)*nodalHull (D.erase y) := by
  let E := D.erase y
  have recover : insert y E=D := Finset.insert_erase hy
  conv_lhs => rw [←recover,nodalHull,Finset.prod_insert (by simp [E])]
  rfl

/-- No nonzero cubic-or-lower trace can realize a five-point
real dormant hull containing zero and one with four true weighted
unit moments and both paid forward marks. The forward target may
itself be one. The scalar hypotheses do not refer to physical order. -/
theorem real_five_dormant_two_endpoint_marks_false (D : Finset ℝ) (fD : D.card=5)
    (origin : 0∈D) (one : 1∈D) {P : ℝ[X]} (pn : P≠0) (pd : P.natDegree≤3)
    (unit : ∀ k : Fin 4,(primitive (X^k.val*(P*nodalHull D))).eval 1=0)
    (roots : ∀ z∈D,z≠0 → z≠1 → (twoEndpointJacobiFive ℝ).eval z=0)
    {x : ℝ} (hx : x∈D) (x0 : x≠0)
    (first : (primitive (X*P)).eval x=0)
    (second : (primitive (X^2*P)).eval x=0) : False := by
  let T := (D.erase 0).erase 1
  have afterZero : (1:ℝ)∈D.erase 0 := Finset.mem_erase.mpr ⟨one_ne_zero,one⟩
  have three : T.card=3 := by
    change ((D.erase 0).erase 1).card=3
    rw [Finset.card_erase_of_mem afterZero,Finset.card_erase_of_mem origin,fD]
  have tRoot (y : ℝ) (hy : y∈T) : (twoEndpointJacobiFive ℝ).eval y=0 :=
    roots y (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).2
      (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).1 (Finset.mem_erase.mp hy).1
  have split0 : nodalHull D=X*nodalHull (D.erase 0) := by
    simpa only [map_zero,sub_zero] using hull_split origin
  have split1 : nodalHull (D.erase 0)=(X-1)*nodalHull T := by
    simpa only [map_one,T] using hull_split afterZero
  let W := P*nodalHull T
  have wd : W.natDegree≤6 := natDegree_mul_le_of_le pd (by rw [natDegree_nodalHull,three])
  have moments (k : Fin 4) : twoEndpointMoment k.val W=0 := by
    have e : X^(k.val+1)*((1-X)*W)= -(X^k.val*(P*nodalHull D)) := by
      rw [pow_succ,split0,split1]
      simp only [W]
      ring
    rw [two_endpoint_moment_apply,e,map_neg,eval_neg,unit k,neg_zero]
  obtain ⟨y,hy⟩ := Finset.card_pos.mp (show 0<T.card by rw [three]; decide)
  have w0 : W.eval y=0 := by rw [show W=P*nodalHull T from rfl,eval_mul,nodalHull_eval_of_mem hy,mul_zero]
  obtain ⟨Q,qd,division⟩ := degree_six_two_endpoint_moments_affine_multiple wd moments w0 (tRoot y hy)
  obtain ⟨S,five,entry,jacobi⟩ := real_two_endpoint_jacobi_five_nodal_hull
  have inside : T⊆S := fun y hy=>(entry y).mpr (tRoot y hy)
  let E := S\T
  have two : E.card=2 := by
    change (S\T).card=2
    rw [Finset.card_sdiff_of_subset inside,five,three]
  obtain ⟨a,b,ne,eq⟩ := Finset.card_eq_two.mp two
  have ina : a∈E := by rw [eq]; simp
  have inb : b∈E := by rw [eq]; simp
  have ra : (twoEndpointJacobiFive ℝ).eval a=0 := (entry a).mp (Finset.mem_sdiff.mp ina).1
  have rb : (twoEndpointJacobiFive ℝ).eval b=0 := (entry b).mp (Finset.mem_sdiff.mp inb).1
  let V : ℝ[X] := (X-C a)*(X-C b)
  have ve : nodalHull E=V := by
    rw [eq,nodalHull,Finset.prod_insert (by simp [ne]),Finset.prod_singleton]
  have joined : E∪T=S := Finset.sdiff_union_of_subset inside
  have apart : Disjoint E T := Finset.sdiff_disjoint
  have etc : nodalHull S=nodalHull E*nodalHull T := by
    rw [←joined,nodalHull,Finset.prod_union apart] <;> rfl
  let B := C (132:ℝ)*Q
  have bd : B.natDegree≤1 := (natDegree_C_mul_le _ _).trans qd
  have degB : B.degree≤1 := degree_le_natDegree.trans (by exact_mod_cast bd)
  let α := B.coeff 0
  let β := B.coeff 1
  have bForm : B=C α+C β*X :=
    (eq_X_add_C_of_degree_le_one degB).trans (add_comm _ _)
  have fact : P=(C α+C β*X)*V := by
    apply mul_right_cancel₀ (monic_nodalHull T).ne_zero
    calc
      P*nodalHull T=Q*twoEndpointJacobiFive ℝ := division
      _=(B*V)*nodalHull T := by rw [jacobi,etc,ve]; dsimp [B]; ring
      _=((C α+C β*X)*V)*nodalHull T := by rw [bForm]
  let m (k : ℕ) : ℝ := (primitive (X^k*V)).eval x
  have linear (k : ℕ) : (primitive (X^k*P)).eval x=α*m k+β*m (k+1) := by
    have e : X^k*P=C α*(X^k*V)+C β*(X^(k+1)*V) := by rw [fact,pow_succ]; ring
    simp only [e,m,map_add,eval_add,←Polynomial.smul_eq_C_mul,map_smul,eval_smul,smul_eq_mul]
  have f : α*m 1+β*m 2=0 := by rw [←linear 1,pow_one]; exact first
  have s : α*m 2+β*m 3=0 := by rw [←linear 2]; exact second
  have det : m 1*m 3-(m 2)^2≠0 := by
    by_cases u : x=1
    · simpa only [m,V,pow_one,u] using real_two_endpoint_jacobi_pair_unit_primitive_det_ne_zero ra rb
    · have jx : (twoEndpointJacobiFive ℝ).eval x=0 := roots x hx x0 u
      simpa only [m,V,pow_one] using real_two_endpoint_jacobi_pair_primitive_det_ne_zero ra rb jx
  have a0 : α=0 := (mul_eq_zero.mp (show α*(m 1*m 3-(m 2)^2)=0 by
    linear_combination m 3*f-m 2*s)).resolve_right det
  have b0 : β=0 := (mul_eq_zero.mp (show β*(m 1*m 3-(m 2)^2)=0 by
    linear_combination m 1*s-m 2*f)).resolve_right det
  exact pn (by rw [fact,a0,b0,map_zero,zero_mul,add_zero,zero_mul])

#print axioms real_two_endpoint_jacobi_five_nodal_hull
#print axioms real_five_dormant_two_endpoint_marks_false

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
