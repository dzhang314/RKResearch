module
public import ERK12WidthEighteenRawHeadClockSupport
public import ERK12WidthEighteenRawCoreExactRank

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Module Polynomial RKCert.Endpoint RKCert.OneEscape ERK11BudgetFive
open ERK12.ProtectedPools
open scoped Matrix Classical
noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18 → K}

/-- Every h-active raw original clock sees the same true head.
This is exact support, not just a nonzero individual h or w count.
It is independent of the terminal numerator. -/
theorem actual_all_raw_head_support_eq_active_raw
    (strict : ∀ i j,i ≤ j → A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=7)
    (allRaw : zeroSpace A 5≤ghostSpace b)
    {r : ℕ} (pos : 0<r) {w : Fin 18 → K}
    (head : zeroSpace A 5=chain (diag (nodes A)) (sharpRawAnchoredBalanced A b) w r)
    (rank : finrank K (sharpRawAnchoredBalanced A b)+r=5) :
    allPoolSites (quadraticSeed A b) (reflectedClock A) w=sharpRawHClockSites A b := by
  have raw : w∈ghostSpace b := allRaw (by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
    rw [head]
    exact actual_chain_head_mem (diag (nodes A)) (sharpRawAnchoredBalanced A b) w k)
  apply Finset.eq_of_subset_of_card_le
  · intro a ha
    obtain ⟨i,label,active⟩ := clockPool_live_witness (Finset.mem_filter.mp ha).2
    obtain ⟨hi,wi⟩ := mul_ne_zero_iff.mp active
    have ri : b i=0 := (mul_eq_zero.mp (mem_ghostSpace.mp raw i)).resolve_right wi
    exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ri,hi⟩,label⟩
  · rw [actual_all_raw_exact_head_active_raw_label_count strict ho f6 allRaw rank]
    exact actual_all_raw_head_has_many_nonzero_pools strict ho allRaw pos head rank

#print axioms actual_all_raw_head_support_eq_active_raw

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
