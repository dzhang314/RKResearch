module

public import ERK12WidthEighteenCyclicCommonHigh

@[expose] public section

/-! # An active physical origin excludes all cyclic heads of length at least three -/
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen
open RKResearch Reverse Polynomial Module RKCert.OneEscape RKCert.Endpoint
open RKCert.Endpoint.WeightedClock
open scoped Matrix Classical

noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

private theorem actual_cyclic_afforded_cubic_active_trace
    (strict : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6=6) (nonaligned : firstSeed A b≠0)
    (noEigen : ∀ a : K,diag (reflectedClock A) (firstSeed A b)≠a • firstSeed A b)
    (escape : ¬(back A b 1).map (diag (reflectedClock A))≤back A b 1)
    {v : Fin 18→K} (v4 : v∈zeroSpace A 4) (cv4 : diag (nodes A) v∈zeroSpace A 4) :
    ∃ P : K[X],P.natDegree≤3 ∧ ∀ i,firstSeed A b i≠0 → v i=P.eval (nodes A i) := by
  classical
  let G := weightedSites (reflectedClock A) (firstSeed A b)
  let S := G.image (fun z : K=>1-z)
  have enough : 6≤S.card := by
    rw [show S=G.image (fun z : K=>1-z) from rfl,
      Finset.card_image_of_injective _ (fun a b e=>(sub_right_inj (a:=1)).mp e)]
    exact (actual_minimum_nonaligned_cyclic_flags strict ho f6 nonaligned noEigen escape).2
  obtain ⟨P,pd,pfit⟩ := actual_minimum_cyclic_graded_active_scalar_trace strict ho f6
    nonaligned noEigen escape (j:=4) (by decide) (by decide) (zeroSpace_le_treeSpace A 4 v4)
  obtain ⟨Q,qd,qfit⟩ := actual_minimum_cyclic_graded_active_scalar_trace strict ho f6
    nonaligned noEigen escape (j:=4) (by decide) (by decide) (zeroSpace_le_treeSpace A 4 cv4)
  have degree : (X*P).natDegree≤5 := natDegree_mul_le_of_le (by simp) pd
  have relation : X*P=Q := by
    apply eq_of_degrees_lt_of_eval_finset_eq S
    · exact degree_le_natDegree.trans_lt (by exact_mod_cast (show (X*P).natDegree<S.card by omega))
    · exact degree_le_natDegree.trans_lt (by exact_mod_cast (show Q.natDegree<S.card by omega))
    · intro y hy
      obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨i,act,e⟩ := mem_weightedSites.mp hz
      have clk : 1-z=nodes A i := by rw [←e]; simp [reflectedClock]
      rw [clk,eval_mul,eval_X,←pfit i act,←qfit i act,diag_apply]
  refine ⟨P,?_,pfit⟩
  by_cases pz : P=0
  · simp [pz]
  · have rise := natDegree_X_mul pz
    rw [relation] at rise
    omega

/-- For a head of length at least three the actual early active
origin supplies the polynomial factor for a three-mark detector. -/
theorem CyclicActualHeadFrame.active_origin_cubic_trace_false
    (strict : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6=6) (nonaligned : firstSeed A b≠0)
    (noEigen : ∀ a : K,diag (reflectedClock A) (firstSeed A b)≠a • firstSeed A b)
    (escape : ¬(back A b 1).map (diag (reflectedClock A))≤back A b 1)
    {r : ℕ} (r3 : 3≤r) {U : Submodule K (Fin 18→K)} {w : Fin 18→K}
    (M : CyclicActualHeadFrame A b r U w) (active0 : firstSeed A b 0≠0)
    {v : Fin 18→K} (v4 : v∈zeroSpace A 4) (off : v∉U)
    {R : K[X]} (rd : R.natDegree≤3)
    (fit : ∀ i,firstSeed A b i≠0 → v i=R.eval (nodes A i))
    (paid : ∀ k : Fin 3,((diag (nodes A))^k.val) v∈zeroSpace A 5) : False := by
  have chain := (actual_minimum_head_low_grade_peels strict ho f6 r3 M.head).1 v4
  obtain ⟨H,hd,prof⟩ := M.weighted_chain_profile chain
  have hd' : H.natDegree≤3 := by have := M.head.rank; omega
  have c0 : nodes A (0:Fin 18)=0 := by
    change (∑ i : Fin 18,A 0 i*1)=0
    exact Finset.sum_eq_zero (fun i _=>by rw [strict _ _ (Fin.zero_le _),zero_mul])
  have ev : R.eval 0=0 := by
    calc
      R.eval 0=R.eval (nodes A 0) := congrArg (fun z : K=>R.eval z) c0.symm
      _=v 0 := (fit 0 active0).symm
      _=0 := origin_zeroSpace strict 4 v4
  have dvd : (X : K[X])∣R := by rw [X_dvd_iff,coeff_zero_eq_eval_zero,ev]
  obtain ⟨P,fac⟩ := dvd
  have pd : P.natDegree≤2 := by
    by_cases pn : P=0
    · simp [pn]
    · rw [fac,natDegree_X_mul pn] at rd
      omega
  refine M.first_dormant_mark_block_false strict ho f6 nonaligned noEigen escape
    (zeroSpace_mono A (by decide) v4) off (t:=1) (l:=0) (d:=2) (h:=3)
    (by decide) (by decide) (by decide) (by decide) pd hd' ?_ prof ?_
  · intro i hi
    simpa only [fac,pow_one] using fit i hi
  · intro k
    simpa only [Nat.zero_add] using paid k

/-- An original active origin excludes every minimum cyclic head
of length three, four or five in both raw-mask branches. The
only rank-dependent subcase uses the two genuinely quartic
reads, which supply a cubic scalar trace by exact interpolation. -/
theorem CyclicActualHeadFrame.active_origin_length_ge_three_false
    (strict : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6=6) (nonaligned : firstSeed A b≠0)
    (noEigen : ∀ a : K,diag (reflectedClock A) (firstSeed A b)≠a • firstSeed A b)
    (escape : ¬(back A b 1).map (diag (reflectedClock A))≤back A b 1)
    {r : ℕ} (r3 : 3≤r) {U : Submodule K (Fin 18→K)} {w : Fin 18→K}
    (M : CyclicActualHeadFrame A b r U w) (active0 : firstSeed A b 0≠0) : False := by
  have offThree (v : Fin 18→K) (v3 : v∈zeroSpace A 3) (off : v∉U) : False := by
    obtain ⟨P,pd,fit⟩ := actual_minimum_cyclic_graded_active_scalar_trace strict ho f6
      nonaligned noEigen escape (j:=3) (by decide) (by decide) (zeroSpace_le_treeSpace A 3 v3)
    refine M.active_origin_cubic_trace_false strict ho f6 nonaligned noEigen escape r3 active0
      (zeroSpace_mono A (by decide) v3) off pd fit (fun k=>?_ )
    have hk := k.isLt
    exact zeroSpace_mono A (by omega) (zeroSpace_clock_iterate A v3 k.val)
  have rank := M.head.rank
  obtain rfl|rfl|rfl : r=3 ∨ r=4 ∨ r=5 := by omega
  · have core : zeroSpace A 3≤U := by
      intro v v3
      by_contra h
      exact offThree v v3 h
    obtain ⟨_,w4,cw4,off⟩ := actual_minimum_rank_three_quartic_reads strict ho f6 M.head core
    obtain ⟨P,pd,fit⟩ := actual_cyclic_afforded_cubic_active_trace strict ho f6
      nonaligned noEigen escape w4 cw4
    refine M.active_origin_cubic_trace_false strict ho f6 nonaligned noEigen escape
      (by decide) active0 w4 off pd fit (fun k=>?_ )
    have hk := k.isLt
    obtain h|h|h : k.val=0 ∨ k.val=1 ∨ k.val=2 := by omega
    · rw [h,pow_zero,Module.End.one_apply]
      exact zeroSpace_mono A (by decide) w4
    · rw [h,pow_one]
      exact zeroSpace_mono A (by decide) cw4
    · rw [h,show (2:ℕ)=1+1 by decide,pow_succ',Module.End.mul_eq_comp,LinearMap.comp_apply,pow_one]
      exact diag_zeroSpace A 4 cw4
  · obtain ⟨v,v3,off⟩ := M.length_four_has_noncore_cubic strict ho
      (M.high_quadratic_core strict ho f6 nonaligned noEigen escape (by decide))
    exact offThree v v3 off
  · exact M.length_five_false strict ho f6 nonaligned noEigen escape

#print axioms CyclicActualHeadFrame.active_origin_cubic_trace_false
#print axioms CyclicActualHeadFrame.active_origin_length_ge_three_false

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
