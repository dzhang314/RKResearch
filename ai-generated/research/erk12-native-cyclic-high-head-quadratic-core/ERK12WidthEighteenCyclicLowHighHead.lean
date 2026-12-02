module

public import ERK12WidthEighteenCyclicQuadraticExit
public import ERK12WidthEighteenCyclicGradedTrace
public import ERK12WidthEighteenMinimumHeadPeels
public import ERK12WidthEighteenDistinctIncoming

@[expose] public section

/-! # The true quadratic space is core at visible head lengths four and five -/
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen
open RKResearch Reverse Polynomial Module RKCert.OneEscape RKCert.Endpoint
open RKCert.Endpoint.WeightedClock
open scoped Matrix Classical

noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

/-- The two high head lengths have no off-core true quadratic.
This needs the original visible mask, not an assumed stage-order
row or a choice of a pooled residual coordinate. -/
theorem actual_minimum_cyclic_visible_high_head_quadratic_core
    (strict : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6=6) (nonaligned : firstSeed A b≠0)
    (noEigen : ∀ a : K,diag (reflectedClock A) (firstSeed A b)≠a • firstSeed A b)
    (escape : ¬(back A b 1).map (diag (reflectedClock A))≤back A b 1)
    {r : ℕ} (r4 : 4≤r) {U : Submodule K (Fin 18→K)} {w : Fin 18→K}
    (M : CyclicVisibleRawMask A b r U w) : zeroSpace A 2≤U := by
  intro v hv
  by_contra off
  have low := (actual_minimum_head_low_grade_peels strict ho f6 (by omega : 3≤r)
    M.head).2.2 hv
  obtain ⟨u,hu,Q,dQ,model⟩ := HeadFiber.exists_poly low
  have qd : Q.natDegree≤r-4 := by
    by_cases qz : Q=0
    · simp [qz]
    · have t := (natDegree_lt_iff_degree_lt qz).mpr dQ
      omega
  obtain ⟨P0,_,d0,fit⟩ := M.profile
  have rank := M.head.rank
  let P := P0.comp (1-X)
  have reflectDegree : (1-X : K[X]).natDegree=1 := by
    have e : (1-X : K[X])=-(X-Polynomial.C (1:K)) := by simp [neg_sub]
    rw [e,natDegree_neg,natDegree_X_sub_C]
  have dP : P.natDegree≤finrank K U :=
    natDegree_comp_le.trans (by rw [reflectDegree,mul_one]; exact d0)
  have Hdeg : (P*Q).natDegree≤1 :=
    (natDegree_mul_le_of_le dP qd).trans (by omega)
  have paid (i : Fin 18) : b i*v i=firstSeed A b i*(P*Q).eval (nodes A i) := by
    have zero : b i*u i=0 := by
      by_cases z : b i=0
      · simp [z]
      · have ai : cyclicInternalNullWeights A b i≠0 :=
          fun h=>z ((cyclic_internal_null_weights_zero i).mp h).2.1
        have hu' : u∈ghostSpace (cyclicInternalNullWeights A b) := M.physicalCore ▸ hu
        rw [(mul_eq_zero.mp (mem_ghostSpace.mp hu' i)).resolve_left ai,mul_zero]
    have atI := congrFun fit i
    simp only [weightedEval_apply,Pi.mul_apply] at atI
    have pv : P.eval (nodes A i)=P0.eval (reflectedClock A i) := by
      simp only [P,eval_comp,eval_sub,eval_one,eval_X,reflectedClock,Pi.sub_apply,Pi.one_apply]
    have step : b i*w i=firstSeed A b i*P.eval (nodes A i) := by
      rw [pv,mul_comm (firstSeed A b i) (P0.eval (reflectedClock A i))]
      exact atI.symm
    have ev := congrFun model i
    simp only [Pi.add_apply,weightedEval_apply] at ev
    calc
      b i*v i=b i*(u i+Q.eval (nodes A i)*w i) := congrArg (fun t=>b i*t) ev
      _=b i*u i+Q.eval (nodes A i)*(b i*w i) := by ring
      _=firstSeed A b i*(P*Q).eval (nodes A i) := by rw [zero,step,zero_add,eval_mul]; ring
  obtain ⟨R,rd,trace⟩ := actual_minimum_cyclic_graded_active_scalar_trace strict ho f6
    nonaligned noEigen escape (j:=2) (by decide) (by decide) (zeroSpace_le_treeSpace A 2 hv)
  exact actual_minimum_cyclic_off_core_quadratic_profile_false strict ho f6
    nonaligned noEigen escape M hv off rd Hdeg trace paid

/-- Native complete visible length-five contradiction. The generic
field statement uses shifted formal moments rather than real signs. -/
theorem actual_minimum_cyclic_visible_length_five_false
    (strict : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6=6) (nonaligned : firstSeed A b≠0)
    (noEigen : ∀ a : K,diag (reflectedClock A) (firstSeed A b)≠a • firstSeed A b)
    (escape : ¬(back A b 1).map (diag (reflectedClock A))≤back A b 1)
    {U : Submodule K (Fin 18→K)} {w : Fin 18→K}
    (M : CyclicVisibleRawMask A b 5 U w) : False := by
  have rank := M.head.rank
  have ub : U=⊥ := Submodule.finrank_eq_zero.mp (by omega)
  have seed := actual_minimum_cyclic_visible_high_head_quadratic_core strict ho f6
    nonaligned noEigen escape (by decide) M (monomialStageDefect_mem A 1)
  rw [ub,Submodule.mem_bot] at seed
  have c0 : nodes A (0:Fin 18)=0 := by
    change (∑ i : Fin 18,A 0 i*1)=0
    exact Finset.sum_eq_zero (fun i _=>by rw [strict _ _ (Fin.zero_le _),zero_mul])
  have one : mat A (nodes A) 1=0 := by
    change (∑ i : Fin 18,A 1 i*nodes A i)=0
    apply Finset.sum_eq_zero
    intro i _
    by_cases z : i=0
    · rw [z,c0,mul_zero]
    · have lower : (1 : Fin 18) ≤ i := by
        by_contra! lt
        exact z ((Fin.lt_one_iff i).mp lt)
      rw [strict _ _ lower,zero_mul]
  have defect : monomialStageDefect A 1 1=2*mat A (nodes A) 1-(nodes A 1)^2 := by
    simp [monomialStageDefect,pow_one,mat_apply]
  have read : monomialStageDefect A 1 1= -(nodes A 1)^2 := by
    rw [defect,one,mul_zero,zero_sub]
  have z := congrFun seed 1
  change monomialStageDefect A 1 1=0 at z
  rw [read,neg_eq_zero] at z
  exact pow_ne_zero 2 (actual_width_eighteen_second_clock_ne_zero strict ho) z

#print axioms actual_minimum_cyclic_visible_high_head_quadratic_core
#print axioms actual_minimum_cyclic_visible_length_five_false

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
