module

public import ERK12WidthEighteenCyclicActiveClocks
public import ERK12WidthEighteenCyclicCommonDormant
public import ERK12WidthEighteenCyclicGradedTrace

@[expose] public section

/-! # Actual quartic and scalar fits for the length-two common cyclic head -/
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen
open RKResearch Reverse Polynomial Module RKCert.OneEscape RKCert.Endpoint
open RKCert.Endpoint.WeightedClock
open scoped Matrix Classical

noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

/-- The genuine length-two head has a nonzero quartic trace and
a cubic weighted fit on the original physical coordinates. The
cubic is allowed to be zero in the wholly raw alternative. -/
structure CyclicPaidQuarticHead (A : Matrix (Fin 18) (Fin 18) K) (b : Fin 18→K)
    (w : Fin 18→K) (R H : K[X]) : Prop where
  quartic : w∈zeroSpace A 4
  nonzero : R≠0
  degree : R.natDegree≤4
  cubic : H.natDegree≤3
  trace : ∀ i,firstSeed A b i≠0 → w i=R.eval (nodes A i)
  weighted : ∀ i,b i*w i=firstSeed A b i*H.eval (nodes A i)

theorem CyclicActualHeadFrame.rank_two_paid_quartic
    (strict : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6=6) (nonaligned : firstSeed A b≠0)
    (noEigen : ∀ a : K,diag (reflectedClock A) (firstSeed A b)≠a • firstSeed A b)
    (escape : ¬(back A b 1).map (diag (reflectedClock A))≤back A b 1)
    {U : Submodule K (Fin 18→K)} {w : Fin 18→K}
    (M : CyclicActualHeadFrame A b 2 U w) :
    ∃ R H : K[X],CyclicPaidQuarticHead A b w R H := by
  obtain ⟨_,_,_,eq4⟩ := actual_minimum_cyclic_rank_two_quartic_four strict ho f6
    nonaligned noEigen escape M.head
  have w4 : w∈zeroSpace A 4 := by
    rw [eq4]
    exact (show K∙w≤U⊔K∙w from le_sup_right) (Submodule.mem_span_singleton_self _)
  obtain ⟨R,rd,fit⟩ := actual_minimum_cyclic_graded_active_scalar_trace strict ho f6
    nonaligned noEigen escape (j:=4) (by decide) (by decide) (zeroSpace_le_treeSpace A 4 w4)
  let C := diag (nodes A)
  have fits : w∈chain C U w 1 := by
    change w∈U⊔K∙((C^0) w)
    rw [pow_zero,Module.End.one_apply]
    exact (show K∙w≤U⊔K∙w from le_sup_right) (Submodule.mem_span_singleton_self _)
  obtain ⟨H,hd,hfit⟩ := M.weighted_chain_profile fits
  have rk := M.head.rank
  have h3 : H.natDegree≤3 := by omega
  have outside : w∉U := by
    intro wU
    have cw : C w∈U := M.head.stable (Submodule.mem_map_of_mem wU)
    have ccw : C (C w)∈U := M.head.stable (Submodule.mem_map_of_mem cw)
    have U_le : U≤chain C U w 2 :=
      ((clock_chain_le_iff (T:=C) (U:=U) (w:=w) 2).mp le_rfl).1
    exact actual_minimum_head_next_unpaid strict ho f6 M.head
      (by simpa only [C,pow_two,Module.End.mul_eq_comp,LinearMap.comp_apply] using U_le ccw)
  obtain ⟨i,ig,iw⟩ := M.pure_noncore_has_active_value strict
    (zeroSpace_mono A (by decide) w4) outside
  exact ⟨R,H,w4,(fun e=>iw (by rw [fit i ig,e,eval_zero])),rd,h3,fit,hfit⟩

/-- The original sixth numerical space decomposes at an actual
degree-six scalar part and the paid quadratic multiple of the
head, together with the literal core. -/
theorem CyclicActualHeadFrame.rank_two_sixth_model
    (ho : HasOrder 12 A b) {U : Submodule K (Fin 18→K)} {w v : Fin 18→K}
    (M : CyclicActualHeadFrame A b 2 U w) (hv : v∈treeSpace A 6) :
    ∃ (P Q : K[X]) (u : Fin 18→K),P.natDegree≤6 ∧ Q.degree<3 ∧ u∈U ∧
      v=evalNodes A P+(u+weightedEval (nodes A) w Q) := by
  rw [treeSpace_coeff_sup ho (q:=6) (by decide)] at hv
  obtain ⟨_,⟨q,rfl⟩,f,hf,rfl⟩ := Submodule.mem_sup.mp hv
  let P := ofFn 7 q
  have p6 : P.natDegree≤6 := Nat.le_of_lt_succ (ofFn_natDegree_lt (by decide) q)
  have value : coeffEval A 6 q=evalNodes A P := by
    rw [evalNodes_eq_coeffEval A P p6]
    change coeffEval A 6 q=coeffEval A 6 (toFn 7 (ofFn 7 q))
    rw [toFn_comp_ofFn_eq_id]
  rw [M.head.six] at hf
  obtain ⟨u,uU,Q,qd,rel⟩ := HeadFiber.exists_poly hf
  exact ⟨P,Q,u,p6,qd,uU,by rw [value,rel]⟩

/-- True residual moments through degree ten force at least
twelve distinct active abscissae. Original active injectivity
comes from the genuine rank-four quartic in both raw masks. -/
theorem CyclicActualHeadFrame.rank_two_active_offsets_ge_twelve
    (strict : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6=6) (nonaligned : firstSeed A b≠0)
    (noEigen : ∀ a : K,diag (reflectedClock A) (firstSeed A b)≠a • firstSeed A b)
    (escape : ¬(back A b 1).map (diag (reflectedClock A))≤back A b 1)
    {U : Submodule K (Fin 18→K)} {w : Fin 18→K}
    (M : CyclicActualHeadFrame A b 2 U w) :
    12≤(weightedSites (nodes A) (firstSeed A b)).card := by
  classical
  let S := weightedSites (nodes A) (firstSeed A b)
  obtain ⟨i,ig⟩ : ∃ i : Fin 18, firstSeed A b i≠0 := by
    by_contra! all
    exact nonaligned (funext all)
  have distinct := actual_minimum_cyclic_rank_two_residual_clocks_injective strict ho f6
    nonaligned noEigen escape M.head
  let x := nodes A i
  have hx : x∈S := mem_weightedSites.mpr ⟨i,ig,rfl⟩
  change 12≤S.card
  by_contra! small
  let L := Lagrange.basis S id x
  have lDegree : L.natDegree≤10 := by
    change (Lagrange.basis S id x).natDegree≤10
    rw [Lagrange.natDegree_basis (Set.injOn_id _) hx]
    omega
  have paid := mem_annih.mp (reflectedStageRow_annih ho 10 0 (by decide)) _
    (evalNodes_mem_treeSpace A L lDegree)
  change row (firstSeed A b) (evalNodes A L)=0 at paid
  simp only [row_apply,dotProduct,evalNodes_apply] at paid
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)] at paid
  · have e : L.eval x=1 := Lagrange.eval_basis_self (Set.injOn_id _) hx
    change firstSeed A b i*L.eval x=0 at paid
    rw [e,mul_one] at paid
    exact ig paid
  · intro j _ ji
    change firstSeed A b j*L.eval (nodes A j)=0
    by_cases jg : firstSeed A b j=0
    · rw [jg,zero_mul]
    · have jx : nodes A j≠x := fun e=>ji
        (distinct ((HeadFiber.mem_physicalSupport _).mpr jg)
          ((HeadFiber.mem_physicalSupport _).mpr ig) e)
      have jS : nodes A j∈S := mem_weightedSites.mpr ⟨j,jg,rfl⟩
      have e : L.eval (nodes A j)=0 := Lagrange.eval_basis_of_ne (v:=id) jx.symm jS
      rw [e,mul_zero]

#print axioms CyclicActualHeadFrame.rank_two_paid_quartic
#print axioms CyclicActualHeadFrame.rank_two_sixth_model
#print axioms CyclicActualHeadFrame.rank_two_active_offsets_ge_twelve

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
