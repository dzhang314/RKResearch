module
public import ERK12WidthEighteenMinimumRawCoordinateBudget
public import ERK12WidthEighteenMinimumLivingCensus

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Module
open scoped Matrix
noncomputable section

variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

omit [CharZero K] in
/-- Every anchored stable original raw quintic lies in the genuine
maximal clock-invariant pure core. -/
theorem stable_raw_quintic_le_minimum_core {r : ℕ}
    {U : Submodule K (Fin 18→K)} {w : Fin 18→K}
    (head : MinimumLiveHead A r U w)
    (same : (zeroSpace A 5⊓ghostSpace b : Submodule K (Fin 18→K))=
      zeroSpace A 6⊓ghostSpace b) :
    (zeroSpace A 5⊓ghostSpace b : Submodule K (Fin 18→K))≤U := by
  let H : Submodule K (Fin 18→K) := zeroSpace A 5⊓ghostSpace b
  have stable : H.map (diag (nodes A))≤H := by
    rintro _ ⟨v,hv,rfl⟩
    obtain ⟨five,raw⟩ := Submodule.mem_inf.mp hv
    change diag (nodes A) v∈zeroSpace A 5⊓ghostSpace b
    rw [same]
    refine Submodule.mem_inf.mpr ⟨diag_zeroSpace A 5 five,mem_ghostSpace.mpr ?_⟩
    intro i
    rw [diag_apply,mul_left_comm,mem_ghostSpace.mp raw i,mul_zero]
  exact head.maximal H stable inf_le_left

/-- The stable original raw chart has at most seven physical zero
weights (six away from the literal origin). In its high-zero part,
the true raw kernel is exactly the three-dimensional invariant core. -/
theorem actual_minimum_stable_raw_high_census
    (strict : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6=6)
    (same : (zeroSpace A 5⊓ghostSpace b : Submodule K (Fin 18→K))=
      zeroSpace A 6⊓ghostSpace b) :
    (physicalZeroSites b).card≤7 ∧ ((physicalZeroSites b).erase 0).card≤6 ∧
      (6≤(physicalZeroSites b).card → WidthGhostRank A b 5=3 ∧
        ∀ {r : ℕ} {U : Submodule K (Fin 18→K)} {w : Fin 18→K},
          MinimumLiveHead A r U w →
            r=2 ∧ U=(zeroSpace A 5⊓ghostSpace b : Submodule K (Fin 18→K))) := by
  have sameRank : WidthGhostRank A b 5=WidthGhostRank A b 6 :=
    congrArg (fun V : Submodule K (Fin 18→K)=>finrank K V) same
  have small := actual_minimum_stable_raw_kernel_rank_le_three strict ho f6 same
  have caps := actual_minimum_original_zero_budgets strict ho f6
  refine ⟨by omega,by omega,?_⟩
  intro many
  have three : WidthGhostRank A b 5=3 := by omega
  refine ⟨three,?_⟩
  intro r U w head
  have inc := stable_raw_quintic_le_minimum_core head same
  have core := Submodule.finrank_mono inc
  change WidthGhostRank A b 5≤finrank K U at core
  have dim := head.rank
  have lo := head.lengthLower
  refine ⟨by omega,?_⟩
  exact (Submodule.eq_of_le_of_finrank_le inc (by
    change finrank K U≤WidthGhostRank A b 5
    omega)).symm

/-- An entirely raw quintic cannot be stable. The original sextic
then has no visible pure part either and the two raw ranks are 5,6. -/
theorem actual_minimum_entirely_raw_quintic
    (strict : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6=6)
    (raw : zeroSpace A 5≤ghostSpace b) :
    WidthGhostRank A b 5=5 ∧ WidthGhostRank A b 6=6 ∧
      zeroSpace A 6≤ghostSpace b := by
  have k5 : WidthGhostRank A b 5=5 := by
    change finrank K (zeroSpace A 5⊓ghostSpace b : Submodule K (Fin 18→K))=5
    rw [inf_eq_left.mpr raw]
    exact actual_width18_quintic_pure_rank_five strict ho
  have grow : WidthGhostRank A b 5<WidthGhostRank A b 6 := by
    by_contra notGrow
    have same : (zeroSpace A 5⊓ghostSpace b : Submodule K (Fin 18→K))=
        zeroSpace A 6⊓ghostSpace b :=
      Submodule.eq_of_le_of_finrank_le
        (inf_le_inf (zeroSpace_mono A (by decide : 5≤6)) le_rfl)
        (Nat.le_of_not_gt notGrow)
    have small := actual_minimum_stable_raw_kernel_rank_le_three strict ho f6 same
    omega
  have raise := (actual_minimum_growing_raw_weighted_image strict ho f6 grow).1
  have k6 : WidthGhostRank A b 6=6 := by omega
  have eq : (zeroSpace A 6⊓ghostSpace b : Submodule K (Fin 18→K))=
      zeroSpace A 6 := Submodule.eq_of_le_of_finrank_le inf_le_left (by
        change WidthPureRank A 6≤WidthGhostRank A b 6
        omega)
  refine ⟨k5,k6,?_⟩
  rw [←eq]
  exact inf_le_right

omit [CharZero K] in
/-- With actual alignment, the genuine last live slot adds a unit to
the six off-unit living slots. No pure or raw chart is assumed here. -/
theorem actual_width_eighteen_aligned_at_most_eleven_zeros
    (strict : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b)
    {t : Fin 18} (last : LastActive b t) (first : firstSeed A b=0) :
    (physicalZeroSites b).card≤11 := by
  classical
  have off := actual_width_eighteen_living_nonunit_floor ho
  have unit : nodes A t=1 := last.node_eq_one strict first
  have absent : t∉minimumLivingOffUnit A b := by
    intro h
    exact (Finset.mem_filter.mp h).2 unit
  have subset : insert t (minimumLivingOffUnit A b)⊆physicalLivingSites b := by
    intro i hi
    rcases Finset.mem_insert.mp hi with equal|other
    · subst i
      exact mem_physicalLivingSites.mpr last.live
    · exact (Finset.mem_filter.mp other).1
  have d := Finset.card_le_card subset
  rw [Finset.card_insert_of_notMem absent] at d
  have total := physical_zero_live_count b
  omega

#print axioms actual_minimum_stable_raw_high_census
#print axioms actual_minimum_entirely_raw_quintic
#print axioms actual_width_eighteen_aligned_at_most_eleven_zeros

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
