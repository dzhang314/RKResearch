module
public import ERK12ProtectedClockPools

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.ProtectedPools
open RKResearch Module Reverse ERK11BudgetFive
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] {s : ℕ}

/-- Two actual distinct living clocks earn a two-slot debit
for the number of separated h pools in any supported column
whose b pools vanish. No value at those two slots is required. -/
theorem protected_two_slot_debit_for_h_pools (b h c v : Fin s→K) (S : Finset (Fin s))
    (support : ∀ i ∉ S,v i=0)
    {p q : Fin s} (pS : p ∈ S) (qS : q ∈ S) (bp : b p ≠ 0) (bq : b q ≠ 0) (different : c p ≠ c q)
    (balanced : ∀ z,clockCharge b c v z=0) :
    (allPoolSites h c v).card+2 ≤ S.card := by
  classical
  let R := S.filter (fun i=>b i=0)
  let L := S.filter (fun i=>b i ≠ 0)
  let T := activeProduct b v
  let U := T.image c
  have part : R.card+L.card=S.card := Finset.card_filter_add_card_filter_not (fun i=>b i=0)
  have pL : p ∈ L := Finset.mem_filter.mpr ⟨pS,bp⟩
  have qL : q ∈ L := Finset.mem_filter.mpr ⟨qS,bq⟩
  have pq : p ≠ q := fun eq=>different (congrArg c eq)
  have two : 1 < L.card := Finset.one_lt_card.mpr ⟨p,pL,q,qL,pq⟩
  have tl : T⊆L := by
    intro i hi
    obtain ⟨li,vi⟩ := mul_ne_zero_iff.mp (mem_activeProduct.mp hi)
    exact Finset.mem_filter.mpr ⟨by by_contra absent; exact vi (support i absent),li⟩
  have tc : T.card ≤ L.card := Finset.card_le_card tl
  have paid := balanced_touched_clock_count b c v balanced
  change 2*U.card ≤ T.card at paid
  have cover : allPoolSites h c v⊆ R.image c∪U := by
    intro z hz
    obtain ⟨i,ci,nz⟩ := clockPool_live_witness (Finset.mem_filter.mp hz).2
    have vi := (mul_ne_zero_iff.mp nz).2
    have iS : i ∈ S := by by_contra absent;exact vi (support i absent)
    by_cases bi : b i=0
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨iS,bi⟩,ci⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i,mem_activeProduct.mpr (mul_ne_zero bi vi),ci⟩)
  have rh : (R.image c).card ≤ R.card := Finset.card_image_le
  have le := (Finset.card_le_card cover).trans (Finset.card_union_le (R.image c) U)
  by_cases enough : 3 ≤ L.card
  · omega
  · have l2 : L.card=2 := by omega
    have pairIn : {p,q}⊆L := by
      intro i hi
      rcases Finset.mem_insert.mp hi with e | e
      · rwa [e]
      · rw [Finset.mem_singleton.mp e]
        exact qL
    have pairEq : {p,q}=L := Finset.eq_of_subset_of_card_le pairIn (by rw [l2];simp [pq])
    have inj {i j : Fin s} (il : i ∈ L) (jl : j ∈ L) (equal : c i=c j) : i=j := by
      rw [←pairEq] at il jl
      simp only [Finset.mem_insert,Finset.mem_singleton] at il jl
      rcases il with rfl|rfl <;> rcases jl with rfl|rfl
      · rfl
      · exact (different equal).elim
      · exact (different equal.symm).elim
      · rfl
    have zt : T=∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i hi
      obtain ⟨j,nj,cj,jtap⟩ := zero_clock_pool_has_other (balanced (c i)) rfl (mem_activeProduct.mp hi)
      exact nj (inj (tl (mem_activeProduct.mpr jtap)) (tl hi) cj)
    have uu : U.card=0 := by simp [U,zt]
    omega


#print axioms protected_two_slot_debit_for_h_pools
end
end RKResearch.Certified.Graded.ERK12.ProtectedPools
end
