module

public import ERK12WidthEighteenCyclicCommonMarkExit
public import ERK12WidthEighteenCyclicGradedTrace
public import ERK12WidthEighteenMinimumHeadPeels
public import ERK12WidthEighteenDistinctIncoming
public import ERKLiteralPhysicalSuffix

@[expose] public section

/-! # The original quadratic defect handles the two highest cyclic heads -/
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen
open RKResearch Reverse Polynomial Module RKCert.OneEscape RKCert.Endpoint
open scoped Matrix Classical

noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

/-- Ordinary clock multiplication moves a true pure vector one
grade per power, without choosing a physical support. -/
theorem zeroSpace_clock_iterate
    {s : ℕ} (B : Matrix (Fin s) (Fin s) K) {j : ℕ} {v : Fin s→K} (vJ : v∈zeroSpace B j) :
    ∀ k : ℕ, ((diag (nodes B))^k) v∈zeroSpace B (j+k) := by
  intro k
  induction k with
  | zero => simpa only [pow_zero,Module.End.one_apply,Nat.add_zero] using vJ
  | succ k h =>
    rw [pow_succ',Module.End.mul_eq_comp,LinearMap.comp_apply,Nat.add_succ]
    exact diag_zeroSpace B (j+k) h

/-- At the actual second stage, the first quadratic defect is
minus the square of its nonzero clock. -/
theorem actual_width_eighteen_second_quadratic_defect_ne_zero
    (strict : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b) :
    monomialStageDefect A 1 (1:Fin 18)≠0 := by
  have c0 : nodes A (0:Fin 18)=0 := by
    change (∑ i : Fin 18,A 0 i*1)=0
    exact Finset.sum_eq_zero (fun i _=>by rw [strict _ _ (Fin.zero_le _),zero_mul])
  have ac : mat A (nodes A) 1=0 := by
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
    simp [monomialStageDefect,pow_one]
  rw [defect,ac,mul_zero,zero_sub]
  exact neg_ne_zero.mpr (pow_ne_zero 2 (actual_width_eighteen_second_clock_ne_zero strict ho))

/-- In either raw mask, an actual head of length at least four
has all its quadratic pures in the original literal core. -/
theorem CyclicActualHeadFrame.high_quadratic_core
    (strict : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6=6) (nonaligned : firstSeed A b≠0)
    (noEigen : ∀ a : K,diag (reflectedClock A) (firstSeed A b)≠a • firstSeed A b)
    (escape : ¬(back A b 1).map (diag (reflectedClock A))≤back A b 1)
    {r : ℕ} (r4 : 4≤r) {U : Submodule K (Fin 18→K)} {w : Fin 18→K}
    (M : CyclicActualHeadFrame A b r U w) : zeroSpace A 2≤U := by
  intro v hv
  by_contra off
  have chain := (actual_minimum_head_low_grade_peels strict ho f6 (by omega : 3≤r)
    M.head).2.2 hv
  obtain ⟨H,hd,profile⟩ := M.weighted_chain_profile chain
  have hd' : H.natDegree≤1 := by have := M.head.rank; omega
  obtain ⟨P,pd,fit⟩ := actual_minimum_cyclic_graded_active_scalar_trace strict ho f6
    nonaligned noEigen escape (j:=2) (by decide) (by decide) (zeroSpace_le_treeSpace A 2 hv)
  refine M.first_dormant_mark_block_false strict ho f6 nonaligned noEigen escape
    (zeroSpace_mono A (by decide) hv) off (t:=0) (l:=1) (d:=2) (h:=1)
    (by decide) (by decide) (by decide) (by decide) pd hd' ?_ profile ?_
  · intro i act
    simpa only [pow_zero,one_mul] using fit i act
  · intro k
    have h := k.isLt
    exact zeroSpace_mono A (by omega) (zeroSpace_clock_iterate A hv (1+k.val))

/-- Length five is impossible in both actual raw masks. -/
theorem CyclicActualHeadFrame.length_five_false
    (strict : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6=6) (nonaligned : firstSeed A b≠0)
    (noEigen : ∀ a : K,diag (reflectedClock A) (firstSeed A b)≠a • firstSeed A b)
    (escape : ¬(back A b 1).map (diag (reflectedClock A))≤back A b 1)
    {U : Submodule K (Fin 18→K)} {w : Fin 18→K}
    (M : CyclicActualHeadFrame A b 5 U w) : False := by
  have rank := M.head.rank
  have ub : U=⊥ := Submodule.finrank_eq_zero.mp (by omega)
  have qU := M.high_quadratic_core strict ho f6 nonaligned noEigen escape (by decide)
    (monomialStageDefect_mem A 1)
  rw [ub,Submodule.mem_bot] at qU
  exact actual_width_eighteen_second_quadratic_defect_ne_zero strict ho
    (by simpa only [Pi.zero_apply] using congrFun qU 1)

/-- At length four, once every quadratic pure is core, its
leading physical defect is exactly the only core direction.
Its true cubic advance cannot also lie in that direction:
then the original stage would have a dead literal column
and zero ordinary weight, so it could be deleted. -/
theorem CyclicActualHeadFrame.length_four_has_noncore_cubic
    (strict : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b)
    {U : Submodule K (Fin 18→K)} {w : Fin 18→K}
    (M : CyclicActualHeadFrame A b 4 U w) (core : zeroSpace A 2≤U) :
    ∃ v : Fin 18→K,v∈zeroSpace A 3 ∧ v∉U := by
  let q := monomialStageDefect A 1
  let u := coordinate (K:=K) (1:Fin 18)
  have qU : q∈U := core (monomialStageDefect_mem A 1)
  have qn : q 1≠0 := actual_width_eighteen_second_quadratic_defect_ne_zero strict ho
  have mask : cyclicInternalNullWeights A b 1=0 := by
    by_contra z
    exact qn (M.core_read_zero z qU)
  have ub : b 1=0 := ((cyclic_internal_null_weights_zero 1).mp mask).2.1
  have uU : u∈U := by rw [M.physicalCore]; exact axis_in_ghostSpace mask
  have un : u≠0 := by
    intro z
    have h := congrFun z (1:Fin 18)
    simpa [u,coordinate] using h
  have plane : U=K∙u := by
    symm
    apply Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).mpr uU)
    rw [finrank_span_singleton un]
    have := M.head.rank
    omega
  refine ⟨mat A q,mat_zeroSpace ho 2 (by decide) (monomialStageDefect_mem A 1),?_⟩
  intro aqU
  rw [plane] at qU aqU
  obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp qU
  obtain ⟨x,hx⟩ := Submodule.mem_span_singleton.mp aqU
  have a1 : a=q 1 := by simpa [u,coordinate,Pi.smul_apply] using congrFun ha 1
  have an : a≠0 := by rwa [a1]
  have read (i : Fin 18) : mat A q i=a*A i 1 := by
    rw [←ha,map_smul]
    change a*row (A i) (coordinate (K:=K) 1)=_
    rw [row_coordinate]
  have x0 : x=0 := by
    simpa [u,coordinate,Pi.smul_apply,read 1,strict 1 1 le_rfl] using congrFun hx 1
  rw [x0,zero_smul] at hx
  have dead (i : Fin 18) : A i 1=0 := by
    apply (mul_eq_zero.mp ?_).resolve_left an
    rw [←read,←hx,Pi.zero_apply]
  obtain ⟨B,w,st,ord⟩ := strict_crop_one_unused_zero_weight (n:=17) strict ho 1 dead ub
  exact (by decide : ¬18≤17) (ord.erk_order_twelve_stages_field st)

#print axioms actual_width_eighteen_second_quadratic_defect_ne_zero
#print axioms CyclicActualHeadFrame.high_quadratic_core
#print axioms CyclicActualHeadFrame.length_five_false
#print axioms CyclicActualHeadFrame.length_four_has_noncore_cubic

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
