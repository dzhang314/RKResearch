module

public import ERK12WidthEighteenCyclicCommonHigh

@[expose] public section

/-! # The genuine cubic scalar model at both remaining higher head lengths -/
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen
open RKResearch Reverse Polynomial Module RKCert.OneEscape RKCert.Endpoint
open RKCert.Endpoint.WeightedClock
open scoped Matrix Classical

noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

/-- A single original cubic fit with two actual quartic inputs
and the next actual quintic input. The physical output profile
has degree at most two. The clock-chain model is genuine and
has at most one nonconstant term at length four. -/
structure CyclicPaidCubicProfile (A : Matrix (Fin 18) (Fin 18) K) (b : Fin 18→K)
    (r : ℕ) (U : Submodule K (Fin 18→K)) (w v : Fin 18→K) (P H : K[X]) : Prop where
  quartic : v∈zeroSpace A 4
  nextQuartic : diag (nodes A) v∈zeroSpace A 4
  nextQuintic : diag (nodes A) (diag (nodes A) v)∈zeroSpace A 5
  outside : v∉U
  chain : v∈RKCert.OneEscape.chain (diag (nodes A)) U w (r-2)
  cubic : P.natDegree≤3
  active : ∀ i, firstSeed A b i≠0 → v i=P.eval (nodes A i)
  quadratic : H.natDegree≤2
  weighted : ∀ i,b i*v i=firstSeed A b i*H.eval (nodes A i)

private theorem actual_cubic_trace_from_two_quartic_reads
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
  have deg : (X*P).natDegree≤5 := natDegree_mul_le_of_le (by simp) pd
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

/-- At length three or four, both original raw masks furnish the
same genuine cubic scalar profile, whether or not the quartic
rank is itself maximum inside the measured head. -/
theorem CyclicActualHeadFrame.exists_paid_cubic_profile
    (strict : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6=6) (nonaligned : firstSeed A b≠0)
    (noEigen : ∀ a : K,diag (reflectedClock A) (firstSeed A b)≠a • firstSeed A b)
    (escape : ¬(back A b 1).map (diag (reflectedClock A))≤back A b 1)
    {r : ℕ} (r3 : 3≤r) (r4 : r≤4) {U : Submodule K (Fin 18→K)} {w : Fin 18→K}
    (M : CyclicActualHeadFrame A b r U w) :
    ∃ (v : Fin 18→K) (P H : K[X]),CyclicPaidCubicProfile A b r U w v P H := by
  classical
  have atom {v : Fin 18→K}
      (v4 : v∈zeroSpace A 4) (cv4 : diag (nodes A) v∈zeroSpace A 4) (off : v∉U)
      (fits : v∈chain (diag (nodes A)) U w (r-2)) :
      ∃ (v : Fin 18→K) (P H : K[X]),CyclicPaidCubicProfile A b r U w v P H := by
    obtain ⟨P,pd,pf⟩ := actual_cubic_trace_from_two_quartic_reads strict ho f6
      nonaligned noEigen escape v4 cv4
    obtain ⟨H,hd,hf⟩ := M.weighted_chain_profile fits
    have hd' : H.natDegree≤2 := by have := M.head.rank; omega
    exact ⟨v,P,H,⟨v4,cv4,diag_zeroSpace A 4 cv4,off,fits,pd,pf,hd',hf⟩⟩
  have peel := (actual_minimum_head_low_grade_peels strict ho f6 r3 M.head).2.1
  have low (v : Fin 18→K) (v3 : v∈zeroSpace A 3) (off : v∉U) :
      ∃ (v : Fin 18→K) (P H : K[X]),CyclicPaidCubicProfile A b r U w v P H :=
    atom (zeroSpace_mono A (by decide) v3) (diag_zeroSpace A 3 v3) off (peel v3)
  obtain rfl|rfl : r=3 ∨ r=4 := by omega
  · by_cases cubicCore : zeroSpace A 3≤U
    · obtain ⟨_,w4,cw4,off⟩ := actual_minimum_rank_three_quartic_reads strict ho f6 M.head cubicCore
      have first := ((clock_chain_le_iff
        (T:=diag (nodes A)) (U:=U) (w:=w) 1).mp le_rfl).2 0 (by decide)
      have w1 : w∈chain (diag (nodes A)) U w (3-2) := by
        simpa only [pow_zero,Module.End.one_apply] using first
      exact atom w4 cw4 off w1
    · obtain ⟨v,v3,off⟩ := Set.not_subset.mp cubicCore
      exact low v v3 off
  · obtain ⟨v,v3,off⟩ := M.length_four_has_noncore_cubic strict ho
      (M.high_quadratic_core strict ho f6 nonaligned noEigen escape (by decide))
    exact low v v3 off

#print axioms CyclicActualHeadFrame.exists_paid_cubic_profile

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
