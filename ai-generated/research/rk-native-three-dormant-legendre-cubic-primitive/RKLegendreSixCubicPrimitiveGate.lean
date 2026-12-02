module

public import ERK12WidthEighteenRealGaussOmittedPrimitive
public import RKFormalPrimitiveMarkKernel

@[expose] public section

/-! # The exact omitted Legendre primitive for a cubic dormant hull -/
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen
open Polynomial RKCert.Endpoint NativeMoments

noncomputable section

private theorem lower_degree_of_top_cancel {K : Type*} [Field K]
    {P Q : K[X]} (pd : P.natDegree≤6) (qd : Q.natDegree≤6)
    (top : P.coeff 6=Q.coeff 6) : (P-Q).natDegree≤5 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro n nn
  by_cases e : n=6
  · rw [e,coeff_sub,top,sub_self]
  · rw [coeff_sub,coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree<n),
      coeff_eq_zero_of_natDegree_lt (by omega : Q.natDegree<n),sub_zero]

theorem minimum_legendre_six_top_coeff {K : Type*} [Field K] [CharZero K] :
    (minimumLegendreSix K).coeff 6=924 := by
  classical
  rw [minimumLegendreSix,ofFn_coeff_eq_val_of_lt _ (by decide : 6<7)]
  norm_num [minimumLegendreSixCoeff]

theorem minimum_legendre_six_primitive_moment {K : Type*} [Field K] [CharZero K]
    (k : Fin 6) : (primitive (X^k.val*minimumLegendreSix K)).eval 1=0 := by
  classical
  rw [minimumLegendreSix,ofFn_eq_sum_monomial,Finset.mul_sum,map_sum,eval_finsetSum]
  refine (Finset.sum_congr rfl (fun j _=>?_)).trans (minimum_legendre_six_scalar_moments (K:=K) k)
  rw [X_pow_mul_monomial,primitive_monomial,eval_monomial,one_pow,mul_one]
  congr 2
  omega

/-- The ordinary moments of degrees 0 through 5 single out the
normalized shifted Legendre line inside degree at most six. -/
theorem degree_six_unit_moments_legendre_line {K : Type*} [Field K] [CharZero K]
    {P : K[X]} (pd : P.natDegree≤6)
    (zero : ∀ k : Fin 6, (primitive (X^k.val*P)).eval 1=0) :
    ∃ a : K,P=C a*minimumLegendreSix K := by
  let a : K := P.coeff 6/924
  let Q := C a*minimumLegendreSix K
  have qd : Q.natDegree≤6 :=
    (natDegree_C_mul_le a _).trans minimum_legendre_six_nat_degree_le
  have top : P.coeff 6=Q.coeff 6 := by
    dsimp [Q]
    rw [coeff_C_mul,minimum_legendre_six_top_coeff]
    exact (div_mul_cancel₀ _ (by norm_num : (924:K)≠0)).symm
  refine ⟨a,sub_eq_zero.mp (primitive_shifted_marks_detect_at
      (lower_degree_of_top_cancel pd qd top) (z:=1) one_ne_zero 0 ?_)⟩
  intro k
  simp only [Nat.zero_add,mul_sub,map_sub,eval_sub,zero k,zero_sub,neg_eq_zero]
  have shift : X^k.val*Q=C a*(X^k.val*minimumLegendreSix K) := by dsimp [Q]; ring
  rw [shift,←Polynomial.smul_eq_C_mul,map_smul,eval_smul,minimum_legendre_six_primitive_moment,smul_zero]

/-- A real cubic profile times a three-site dormant hull, with
all six unit moments zero, has a nonzero first primitive at every
original dormant clock. The exact interval gate is the already
certified omitted-root primitive; no re-computation of roots is
needed here. -/
theorem real_three_dormant_cubic_primitive_ne_zero
    (T : Finset ℝ) (three : T.card=3) {P : ℝ[X]} (pn : P≠0) (pd : P.natDegree≤3)
    (zero : ∀ k : Fin 6,(primitive (X^k.val*(P*nodalHull T))).eval 1=0)
    {x : ℝ} (hx : x∈T) : (primitive (X*P)).eval x≠0 := by
  classical
  have prodDegree : (P*nodalHull T).natDegree≤6 :=
    natDegree_mul_le_of_le pd (by rw [natDegree_nodalHull,three])
  obtain ⟨a,identity⟩ := degree_six_unit_moments_legendre_line prodDegree zero
  have an : a≠0 := by
    intro a0
    apply mul_ne_zero pn (monic_nodalHull T).ne_zero
    simpa only [a0,map_zero,zero_mul] using identity
  obtain ⟨z,inc,_,root⟩ := real_shifted_legendre_six_exact_boxes
  let S := Finset.univ.image z
  have six : S.card=6 := by
    change (Finset.univ.image z).card=6
    rw [Finset.card_image_of_injective _ inc.injective,Finset.card_univ,Fintype.card_fin]
  have allS (s : ℝ) (hs : s∈S) : (minimumLegendreSix ℝ).eval s=0 := by
    obtain ⟨i,_,e⟩ := Finset.mem_image.mp hs
    exact (root s).mpr ⟨i,e⟩
  have allT (s : ℝ) (hs : s∈T) : (minimumLegendreSix ℝ).eval s=0 := by
    have f := congrArg (fun R : ℝ[X]=>R.eval s) identity
    rw [eval_mul,nodalHull_eval_of_mem hs,mul_zero,eval_mul,eval_C] at f
    exact (mul_eq_zero.mp f.symm).resolve_left an
  have inside : T⊆S := by
    intro s hs
    obtain ⟨i,e⟩ := (root s).mp (allT s hs)
    exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,e⟩
  let L := minimumLegendreSix ℝ
  let Q := C 924*nodalHull S
  have qd : Q.natDegree≤6 := (natDegree_C_mul_le _ _).trans (by rw [natDegree_nodalHull,six])
  have lc : (nodalHull S).coeff 6=1 := by
    rw [←show (nodalHull S).natDegree=6 by rw [natDegree_nodalHull,six],
      coeff_natDegree]
    exact (monic_nodalHull S).leadingCoeff
  have qa : Q.coeff 6=924 := by
    change (C (924:ℝ)*nodalHull S).coeff 6=924
    rw [coeff_C_mul,lc,mul_one]
  have top : L.coeff 6=Q.coeff 6 := minimum_legendre_six_top_coeff.trans qa.symm
  have bound : (L-Q).natDegree≤5 :=
    lower_degree_of_top_cancel minimum_legendre_six_nat_degree_le qd top
  have short : (L-Q).natDegree < S.card := by omega
  have fact : L=Q := by
    apply sub_eq_zero.mp
    apply eq_zero_of_degree_lt_of_eval_finset_eq_zero S
    · exact degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr short)
    · intro s hs
      rw [eval_sub,show L.eval s=0 from allS s hs]
      change 0-(C (924:ℝ)*nodalHull S).eval s=0
      rw [eval_mul,nodalHull_eval_of_mem hs,mul_zero,sub_zero]
  let E := S\T
  have threeE : E.card=3 := by
    change (S\T).card=3
    rw [Finset.card_sdiff_of_subset inside,six,three]
  have outsideE : x∉E := fun e=>(Finset.mem_sdiff.mp e).2 hx
  have joined : E∪T=S := Finset.sdiff_union_of_subset inside
  have separate : Disjoint E T := Finset.sdiff_disjoint
  have hullFactor : nodalHull S=nodalHull E*nodalHull T := by
    rw [←joined,nodalHull,Finset.prod_union separate] <;> rfl
  have shape : P=C (924*a)*nodalHull E := by
    apply mul_right_cancel₀ (monic_nodalHull T).ne_zero
    calc
      P*nodalHull T=C a*L := identity
      _=C a*Q := by rw [fact]
      _=(C (924*a)*nodalHull E)*nodalHull T := by
        change C a*(C 924*nodalHull S)=_
        rw [hullFactor,map_mul]
        ring
  have gate := real_legendre_six_omitted_primitive E x (by rw [threeE]; decide)
    (fun s h=>allS s (Finset.mem_sdiff.mp h).1) (allT x hx) outsideE
  have nonzero : (924:ℝ)*a≠0 := mul_ne_zero (by norm_num) an
  have mark : X*P=C (924*a)*(X*nodalHull E) := by rw [shape]; ring
  rw [mark,←Polynomial.smul_eq_C_mul,map_smul,eval_smul,smul_eq_mul]
  exact mul_ne_zero nonzero gate

#print axioms degree_six_unit_moments_legendre_line
#print axioms real_three_dormant_cubic_primitive_ne_zero

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
