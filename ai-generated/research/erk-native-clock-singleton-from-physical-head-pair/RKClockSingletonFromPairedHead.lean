module

public import RKWeightedClockBandIngress
import Mathlib.Tactic.LinearCombination
import Lean.Elab.Tactic.Omega

@[expose] public section

/-! # Balanced physical pairs force a low paid reverse head onto one clock -/
namespace RKResearch.Certified.Graded

open RKCert.Endpoint RKCert.Endpoint.WeightedClock Polynomial Module
open scoped BigOperators Classical

noncomputable section
variable {K : Type*} [Field K] {s : ℕ}

private theorem physical_pool_of_two_supported_reads (c r : Fin s→K) (a : K)
    {i j : Fin s} (ne : i≠j) (ci : c i=a) (cj : c j=a)
    (quiet : ∀ k,c k=a → k≠i → k≠j → r k=0) :
    physicalClockPool c r a=r i+r j := by
  unfold physicalClockPool
  have pull : (∑ k∈({i,j}:Finset (Fin s)),if c k=a then r k else 0)=
      (∑ k : Fin s,if c k=a then r k else 0) := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro k _ notPair
    by_cases ck : c k=a
    · rw [ite_eq_left ck]
      exact quiet k ck
        (fun e=>notPair (Finset.mem_insert.mpr (Or.inl e)))
        (fun e=>notPair (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr e))))
    · rw [ite_eq_right ck]
  rw [←pull,Finset.sum_pair ne,ite_eq_left ci,ite_eq_left cj]

/-- Two reverse marks and their cap forbid exactly two numerical active
labels. With at least three, a paid quartic weighted head is a quadratic
read of the padded reverse head. Its at most five labels leave at most
seven active reverse labels. The resulting separate zero pools of both
h and h·w cannot cancel just one genuine two-row head pair with unequal
head values. Numerical clocks need not be ordered and individual reads
may have either sign. -/
theorem reverse_head_at_most_one_clock_of_physical_pair
    (c b w h : Fin s→K) (L3 L4 : Submodule K (Fin s→K))
    (rank3 : finrank K L3≤2) (rank4 : finrank K L4≤3)
    (escape3 : ¬L3.map (diag c)≤L3)
    (m3 : ∀ k<2,(diag c^k) h∈L3) (m4 : ∀ k<3,(diag c^k) h∈L4)
    (bw4 : (fun i=>b i*w i)∈L4)
    (five : (physicalWeightedClocks c (fun i=>b i*w i)).card≤5)
    (first : ∀ k<7,(∑ i : Fin s,h i*c i^k)=0)
    (mixed : ∀ a,physicalClockPool c (fun i=>h i*w i) a=0)
    {a : K} {i j : Fin s} (ij : i≠j) (ci : c i=a) (cj : c j=a)
    (hi : b i*w i≠0) (unequal : w i≠w j)
    (pair : ∀ k,c k=a → k≠i → k≠j → b k*w k=0) :
    (physicalWeightedClocks c h).card≤1 := by
  let S := physicalWeightedClocks c h
  let W := physicalWeightedClocks c (fun i=>b i*w i)
  by_contra! above
  change 1<S.card at above
  by_cases two : S.card=2
  · have eq := weighted_band_eq_of_clock_marks_and_rank c h L3 2 m3
      (show 2≤S.card by omega) rank3
    apply escape3
    rw [←eq]
    exact clock_map_invariant_of_exact_weighted_band c h 2 two.le
  have eq := weighted_band_eq_of_clock_marks_and_rank c h L4 3 m4
    (show 3≤S.card by omega) rank4
  have band : (fun i=>b i*w i)∈weightedBand c h 3 := eq.symm ▸ bw4
  obtain ⟨P,pd,hP⟩ := mem_weightedBand.mp band
  have row (k : Fin s) : b k*w k=P.eval (c k)*h k := by
    have read := congrFun hP k
    change weightedEval c h P k=b k*w k at read
    rw [weightedEval_apply] at read
    exact read.symm
  have pAt : P.eval a≠0 := by
    intro z
    exact hi (by rw [row i,ci,z,zero_mul])
  have pNonzero : P≠0 := fun z=>pAt (by rw [z,eval_zero])
  have sub : W⊆S := by
    intro x xW
    obtain ⟨k,kx,read⟩ := mem_physical_weighted_clocks.mp xW
    exact mem_physical_weighted_clocks.mpr ⟨k,kx,fun h0=>read (by rw [row k,h0,mul_zero])⟩
  have outside : (S\W).card≤2 := by
    by_contra! large
    apply pNonzero
    apply eq_zero_of_degree_lt_of_eval_finset_eq_zero (S\W)
    · exact pd.trans_le (by exact_mod_cast (show 3≤(S\W).card by omega))
    · intro x xx
      obtain ⟨there,off⟩ := Finset.mem_sdiff.mp xx
      obtain ⟨k,kx,act⟩ := mem_physical_weighted_clocks.mp there
      have r0 : b k*w k=0 := by
        by_contra read
        exact off (mem_physical_weighted_clocks.mpr ⟨k,kx,read⟩)
      rw [row k,kx] at r0
      exact (mul_eq_zero.mp r0).resolve_right act
  have split := Finset.card_sdiff_add_card_eq_card sub
  have cap : S.card≤7 := by change W.card≤5 at five; omega
  have pooled := all_physical_clock_pools_zero_of_moments c h 7 cap first a
  have quiet (k : Fin s) (ck : c k=a) (ki : k≠i) (kj : k≠j) : h k=0 := by
    have z := pair k ck ki kj
    rw [row k,ck] at z
    exact (mul_eq_zero.mp z).resolve_left pAt
  have sum1 := (physical_pool_of_two_supported_reads c h a ij ci cj quiet).symm.trans pooled
  have sum2 := (physical_pool_of_two_supported_reads c (fun k=>h k*w k) a ij ci cj
    (fun k ck ki kj=>by simp only [quiet k ck ki kj,zero_mul])).symm.trans (mixed a)
  have vanish : h i*(w i-w j)=0 := by linear_combination sum2-w j*sum1
  have h0 := (mul_eq_zero.mp vanish).resolve_right (sub_ne_zero.mpr unequal)
  exact hi (by rw [row i,h0,mul_zero])

#print axioms reverse_head_at_most_one_clock_of_physical_pair

end
end RKResearch.Certified.Graded
end
