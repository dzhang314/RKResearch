module

public import RKWeightXJacobiRealRoots
public import RKCert.NodalPrimitive

@[expose] public section

/-! # Four dormant clocks including zero exclude a quadratic trace -/
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen
open Polynomial RKCert.Endpoint
open scoped Classical

noncomputable section

theorem real_weight_x_jacobi_five_nodal_hull :
    ∃ S : Finset ℝ, S.card=5 ∧
      (∀ x : ℝ,x∈S ↔ (weightXJacobiFive ℝ).eval x=0) ∧
      weightXJacobiFive ℝ=C 462*nodalHull S := by
  classical
  obtain ⟨z,inc,_,root⟩ := real_weight_x_jacobi_five_exact_boxes
  let S := Finset.univ.image z
  have count : S.card=5 := by
    change (Finset.univ.image z).card=5
    rw [Finset.card_image_of_injective _ inc.injective,Finset.card_univ,Fintype.card_fin]
  have entry (x : ℝ) : x∈S ↔ (weightXJacobiFive ℝ).eval x=0 := by
    rw [root]
    simp only [S,Finset.mem_image,Finset.mem_univ,true_and]
  let P := weightXJacobiFive ℝ
  let Q := C (462:ℝ)*nodalHull S
  have qd : Q.natDegree≤5 := (natDegree_C_mul_le _ _).trans (by rw [natDegree_nodalHull,count])
  have lc : (nodalHull S).coeff 5=1 := by
    rw [←show (nodalHull S).natDegree=5 by rw [natDegree_nodalHull,count],coeff_natDegree]
    exact (monic_nodalHull S).leadingCoeff
  have qTop : Q.coeff 5=462 := by
    change (C (462:ℝ)*nodalHull S).coeff 5=462
    rw [coeff_C_mul,lc,mul_one]
  have pTop : P.coeff 5=462 := weight_x_jacobi_five_top_coeff
  have pd : P.natDegree≤5 := weight_x_jacobi_five_natDegree_le
  have remainder : (P-Q).natDegree≤4 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro n h
    by_cases e : n=5
    · rw [e,coeff_sub,pTop,qTop,sub_self]
    · rw [coeff_sub,coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree<n),
        coeff_eq_zero_of_natDegree_lt (by omega : Q.natDegree<n),sub_zero]
  have short : (P-Q).natDegree<S.card := by omega
  refine ⟨S,count,entry,sub_eq_zero.mp ?_⟩
  apply eq_zero_of_degree_lt_of_eval_finset_eq_zero S
    (degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr short))
  intro x hx
  rw [eval_sub,show P.eval x=0 from (entry x).mp hx]
  change 0-(C (462:ℝ)*nodalHull S).eval x=0
  rw [eval_mul,nodalHull_eval_of_mem hx,mul_zero,sub_zero]

/-- With four distinct dormant clocks, one of them zero, the
five ordinary hull moments already exclude every nonzero
quadratic trace with zero first primitive at a nonzero dormant
clock. No backward primitive or degree bound on an auxiliary
profile is needed once those five moments are earned. -/
theorem real_weight_x_four_dormant_quadratic_first_primitive_ne_zero
    (T : Finset ℝ) (four : T.card=4) (origin : (0:ℝ)∈T)
    {P : ℝ[X]} (pn : P≠0) (pd : P.natDegree≤2)
    (unit : ∀ k : Fin 5,(primitive (X^k.val*(P*nodalHull T))).eval 1=0)
    {x : ℝ} (hx : x∈T) (xn : x≠0) :
    (primitive (X*P)).eval x≠0 := by
  classical
  let D := T.erase 0
  have three : D.card=3 := by
    change (T.erase 0).card=3
    rw [Finset.card_erase_of_mem origin,four]
  have xD : x∈D := Finset.mem_erase.mpr ⟨xn,hx⟩
  have hull : nodalHull T=X*nodalHull D := by
    have recover : insert 0 D=T := Finset.insert_erase origin
    rw [←recover,nodalHull,Finset.prod_insert (by simp [D]),map_zero,sub_zero]
    rfl
  have degree : (P*nodalHull D).natDegree≤5 :=
    natDegree_mul_le_of_le pd (by rw [natDegree_nodalHull,three])
  have shifted (k : Fin 5) : (primitive (X^(1+k.val)*(P*nodalHull D))).eval 1=0 := by
    have eq : X^(1+k.val)*(P*nodalHull D)=X^k.val*(P*nodalHull T) := by
      rw [hull,pow_add,pow_one]
      ring
    rw [eq]
    exact unit k
  obtain ⟨m,identity⟩ := degree_five_weight_x_unit_moments_jacobi_line degree shifted
  have mn : m≠0 := by
    intro z
    apply mul_ne_zero pn (monic_nodalHull D).ne_zero
    simpa only [z,map_zero,zero_mul] using identity
  have dRoot (a : ℝ) (d : a∈D) : (weightXJacobiFive ℝ).eval a=0 := by
    have e := congrArg (fun Q : ℝ[X]=>Q.eval a) identity
    rw [eval_mul,nodalHull_eval_of_mem d,mul_zero,eval_mul,eval_C] at e
    exact (mul_eq_zero.mp e.symm).resolve_left mn
  obtain ⟨S,five,entry,factor⟩ := real_weight_x_jacobi_five_nodal_hull
  have includeD : D⊆S := fun a h=>(entry a).mpr (dRoot a h)
  let E := S\D
  have two : E.card=2 := by
    change (S\D).card=2
    rw [Finset.card_sdiff_of_subset includeD,five,three]
  obtain ⟨a,b,ne,eq⟩ := Finset.card_eq_two.mp two
  have aE : a∈E := by rw [eq]; simp
  have bE : b∈E := by rw [eq]; simp
  have ra : (weightXJacobiFive ℝ).eval a=0 := (entry a).mp (Finset.mem_sdiff.mp aE).1
  have rb : (weightXJacobiFive ℝ).eval b=0 := (entry b).mp (Finset.mem_sdiff.mp bE).1
  let V : ℝ[X] := (X-C a)*(X-C b)
  have ve : nodalHull E=V := by
    rw [eq,nodalHull,Finset.prod_insert (by simp [ne]),Finset.prod_singleton]
  have reunion : E∪D=S := Finset.sdiff_union_of_subset includeD
  have apart : Disjoint E D := Finset.sdiff_disjoint
  have product : nodalHull S=nodalHull E*nodalHull D := by
    rw [←reunion,nodalHull,Finset.prod_union apart] <;> rfl
  have shape : P=C (462*m)*V := by
    apply mul_right_cancel₀ (monic_nodalHull D).ne_zero
    rw [identity,factor,product,ve,map_mul]
    ring
  have mark : X*P=C (462*m)*(X*V) := by rw [shape]; ring
  have nz : (462:ℝ)*m≠0 := mul_ne_zero (by norm_num) mn
  have gate := real_weight_x_jacobi_pair_first_primitive_ne_zero ra rb (dRoot x xD)
  rw [mark,←Polynomial.smul_eq_C_mul,map_smul,eval_smul,smul_eq_mul]
  exact mul_ne_zero nz gate

#print axioms real_weight_x_jacobi_five_nodal_hull
#print axioms real_weight_x_four_dormant_quadratic_first_primitive_ne_zero

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
