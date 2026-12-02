module

public import ERK12WidthEighteenCyclicCommonFrame

@[expose] public section

/-! # Distinct dormant clocks in both actual cyclic masks -/
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen
open RKResearch Reverse Polynomial Module RKCert.OneEscape RKCert.Endpoint
open RKCert.Endpoint.WeightedClock
open scoped Matrix Classical

noncomputable section
variable {K : Type*} [Field K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

theorem CyclicActualHeadFrame.core_read_zero
    {r : ℕ} {U : Submodule K (Fin 18→K)} {w : Fin 18→K}
    (M : CyclicActualHeadFrame A b r U w) {i : Fin 18}
    (off : cyclicInternalNullWeights A b i≠0) {v : Fin 18→K} (hv : v∈U) : v i=0 := by
  rw [M.physicalCore] at hv
  exact (mul_eq_zero.mp (mem_ghostSpace.mp hv i)).resolve_left off

/-- The core itself is invisible to the original ordinary output
weight at every coordinate. Any pure head packet therefore has
an original pointwise weighted fit of the displayed degree. -/
theorem CyclicActualHeadFrame.weighted_chain_profile
    {r n : ℕ} {U : Submodule K (Fin 18→K)} {w v : Fin 18→K}
    (M : CyclicActualHeadFrame A b r U w)
    (hv : v∈chain (diag (nodes A)) U w n) :
    ∃ P : K[X],P.natDegree≤finrank K U+(n-1) ∧
      ∀ i,b i*v i=firstSeed A b i*P.eval (nodes A i) := by
  obtain ⟨u,hu,Q,dQ,model⟩ := HeadFiber.exists_poly hv
  have qd : Q.natDegree≤n-1 := by
    by_cases qz : Q=0
    · simp [qz]
    · have z := (natDegree_lt_iff_degree_lt qz).mpr dQ
      omega
  obtain ⟨P0,d0,fit⟩ := M.profile
  let P := P0.comp (1-X)
  have reflectDegree : (1-X : K[X]).natDegree=1 := by
    have e : (1-X : K[X])=-(X-Polynomial.C (1:K)) := by simp [neg_sub]
    rw [e,natDegree_neg,natDegree_X_sub_C]
  have dP : P.natDegree≤finrank K U :=
    natDegree_comp_le.trans (by rw [reflectDegree,mul_one]; exact d0)
  refine ⟨P*Q,natDegree_mul_le_of_le dP qd,fun i=>?_⟩
  have zero : b i*u i=0 := by
    by_cases z : b i=0
    · simp [z]
    · have ai : cyclicInternalNullWeights A b i≠0 :=
        fun h=>z ((cyclic_internal_null_weights_zero i).mp h).2.1
      rw [M.core_read_zero ai hu,mul_zero]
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

variable [CharZero K]

/-- Any two off-core physical rows with zero head value have
different clocks, in either raw mask. All fifth-grade evaluations
at these rows would otherwise agree, contradicting the actual
full fifth-grade clock-fibre result. -/
theorem CyclicActualHeadFrame.off_core_head_zero_clock_injective
    (strict : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6=6) (nonaligned : firstSeed A b≠0)
    (noEigen : ∀ a : K,diag (reflectedClock A) (firstSeed A b)≠a • firstSeed A b)
    (escape : ¬(back A b 1).map (diag (reflectedClock A))≤back A b 1)
    {r : ℕ} {U : Submodule K (Fin 18→K)} {w : Fin 18→K}
    (M : CyclicActualHeadFrame A b r U w) {i j : Fin 18}
    (offI : cyclicInternalNullWeights A b i≠0)
    (offJ : cyclicInternalNullWeights A b j≠0)
    (wi : w i=0) (wj : w j=0) (same : nodes A i=nodes A j) : i=j := by
  classical
  by_contra ne
  have sameOnFifth (v : Fin 18→K) (hv : v∈treeSpace A 5) : v i=v j := by
    rw [treeSpace_coeff_sup ho (q:=5) (by decide)] at hv
    obtain ⟨_,⟨p,rfl⟩,f,hf,rfl⟩ := Submodule.mem_sup.mp hv
    rw [M.head.five] at hf
    obtain ⟨u,hu,Q,_,e⟩ := HeadFiber.exists_poly hf
    have fi : f i=0 := by
      rw [e,Pi.add_apply,M.core_read_zero offI hu,weightedEval_apply,wi,mul_zero,zero_add]
    have fj : f j=0 := by
      rw [e,Pi.add_apply,M.core_read_zero offJ hu,weightedEval_apply,wj,mul_zero,zero_add]
    simp only [Pi.add_apply,coeffEval_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
      normTree_clockTree,fi,fj,add_zero,same]
  have yEq : reflectedClock A i=reflectedClock A j := by simp [reflectedClock,same]
  obtain ⟨v,hv,read⟩ := actual_minimum_cyclic_full_fibre strict ho f6 nonaligned noEigen escape
    (reflectedClock A i) (coordinate (K:=K) i)
  have e := (read i rfl).symm.trans ((sameOnFifth v hv).trans (read j yEq.symm))
  have ji : j≠i := fun h=>ne h.symm
  exact (one_ne_zero : (1:K)≠0) (by simpa [coordinate,ji] using e)

/-- A dormant living nonorigin site cannot repeat the actual
origin's zero clock, regardless of either original origin weight. -/
theorem CyclicActualHeadFrame.dormant_nonorigin_clock_ne_zero
    (strict : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6=6) (nonaligned : firstSeed A b≠0)
    (noEigen : ∀ a : K,diag (reflectedClock A) (firstSeed A b)≠a • firstSeed A b)
    (escape : ¬(back A b 1).map (diag (reflectedClock A))≤back A b 1)
    {r : ℕ} {U : Submodule K (Fin 18→K)} {w : Fin 18→K}
    (M : CyclicActualHeadFrame A b r U w) {i : Fin 18}
    (i0 : i≠0) (bi : b i≠0) (gi : firstSeed A b i=0) : nodes A i≠0 := by
  have off : cyclicInternalNullWeights A b i≠0 :=
    fun z=>bi ((cyclic_internal_null_weights_zero i).mp z).2.1
  have off0 : cyclicInternalNullWeights A b (0:Fin 18)≠0 :=
    fun z=>((cyclic_internal_null_weights_zero 0).mp z).1 rfl
  have w0 : w 0=0 := origin_zeroSpace strict 5 M.head_mem_fifth
  have c0 : nodes A 0=0 := by
    change (∑ k : Fin 18,A 0 k*1)=0
    exact Finset.sum_eq_zero (fun k _=>by rw [strict _ _ (Fin.zero_le k),zero_mul])
  intro eq
  exact i0 (M.off_core_head_zero_clock_injective strict ho f6 nonaligned noEigen escape
    off off0 (M.dormant_head_zero bi gi) w0 (eq.trans c0.symm))

#print axioms CyclicActualHeadFrame.weighted_chain_profile
#print axioms CyclicActualHeadFrame.off_core_head_zero_clock_injective
#print axioms CyclicActualHeadFrame.dormant_nonorigin_clock_ne_zero

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
