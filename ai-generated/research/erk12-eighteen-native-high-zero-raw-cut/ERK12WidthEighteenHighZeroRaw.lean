module
public import ERKCleanReceiverRawPrefixFloor
public import ERK12WidthEighteenMinimumResidualRawStrata
public import ERK12WidthEighteenMinimumEntireRawDonorClockFloor
public import ERK12WidthEighteenLivingClockCensus

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Module
open scoped Matrix
noncomputable section

variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

omit [CharZero K] in
private theorem visible_subspace_strict_ghost_rank {V : Submodule K (Fin 18→K)}
    (vis : ¬ V≤ghostSpace b) : finrank K (V⊓ghostSpace b : Submodule K (Fin 18→K)) < finrank K V := by
  apply Submodule.finrank_lt_finrank_of_lt
  refine lt_of_le_of_ne inf_le_left ?_
  intro same
  apply vis
  rw [←same]
  exact inf_le_right

/-- In the actual minimum pure rank, eleven original zero weights
in total, or ten original internal ones, force all sextic pures
to vanish at every living original row. Origin is discarded in the
internal count whatever its own weight. -/
theorem actual_minimum_high_zero_forces_entire_raw
    (strict : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6=6)
    (many : 11≤(physicalZeroSites b).card ∨ 10≤((physicalZeroSites b).erase 0).card) :
    zeroSpace A 6≤ghostSpace b := by
  by_contra visibleSix
  have visibleFive : ¬ zeroSpace A 5≤ghostSpace b := fun rawFive=>
    visibleSix (actual_minimum_entirely_raw_quintic strict ho f6 rawFive).2.2
  have capFive : WidthGhostRank A b 5 < 5 := by
    calc
      WidthGhostRank A b 5 < WidthPureRank A 5 := visible_subspace_strict_ghost_rank visibleFive
      _ = 5 := actual_width18_quintic_pure_rank_five strict ho
  have capSix : WidthGhostRank A b 6 < 6 := by
    calc
      WidthGhostRank A b 6 < WidthPureRank A 6 := visible_subspace_strict_ghost_rank visibleSix
      _ = 6 := f6
  have cap := actual_minimum_original_zero_budgets strict ho f6
  rcases many with total|internal <;> omega

/-- Explicit rank-free input interface; insert the independent
real sharp-rank contradiction, not an assumed missing rank. -/
theorem actual_high_zero_forces_entire_raw_of_sharp_exit
    (strict : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b)
    (sharpExit : WidthPureRank A 6=7 → False)
    (many : 11≤(physicalZeroSites b).card ∨ 10≤((physicalZeroSites b).erase 0).card) :
    zeroSpace A 6≤ghostSpace b := by
  have f6 : WidthPureRank A 6=6 := by
    rcases (actual_width_eighteen_frame strict ho).pure_pairs with lo|sharp|extra
    · exact lo.2
    · exact (sharpExit sharp.2).elim
    · exact (sharpExit extra.2).elim
  exact actual_minimum_high_zero_forces_entire_raw strict ho f6 many

/-- Eleven literal zero weights in all is sufficient without any
additional structural premise or independent sharp-rank exit.
The actual sharp living census alone excludes rank seven here. -/
theorem actual_eleven_total_zeros_force_entire_raw
    (strict : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b)
    (many : 11≤(physicalZeroSites b).card) : zeroSpace A 6≤ghostSpace b := by
  exact actual_high_zero_forces_entire_raw_of_sharp_exit strict ho
    (fun sharp=>(by have cap := actual_sharp_at_most_ten_zero_weights strict ho sharp; omega))
    (Or.inl many)

/-- A first nonzero original living abscissa exists and is preceded
by at least six actual raw sites other than original origin. -/
theorem actual_entire_raw_earliest_living_nonzero_has_six_raw
    (strict : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b)
    (raw : zeroSpace A 6≤ghostSpace b) :
    ∃ i : Fin 18,b i≠0 ∧ nodes A i≠0 ∧
      (∀ j < i,b j≠0 → nodes A j=0) ∧ 6≤(originalInternalRawBefore b i).card := by
  obtain ⟨i,live,clock,earlier,_⟩ := actual_entirely_raw_nonzero_living_cut strict ho raw
  have clean (j : Fin 18) (bj : b j≠0) (v : Fin 18→K)
      (inc : v∈zeroSpace A 6) : v j=0 :=
    (mul_eq_zero.mp (mem_ghostSpace.mp (raw inc) j)).resolve_left bj
  obtain ⟨B,w,sB,orderB⟩ := clean_first_living_nonzero_order_on_original_raw_prefix
    (A:=A) (b:=b) (s:=17) (q:=6) strict clean live clock earlier
  have count := erk_even_midpoint_floor sB orderB (q:=3) (by decide) (by decide)
  exact ⟨i,live,clock,earlier,by omega⟩

/-- A guarded stage-zero count, but no additional rank, terminal,
alignment, or visibility assumption, earns six raw predecessors. -/
theorem actual_eleven_total_zeros_earliest_living_nonzero_has_six_raw
    (strict : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b)
    (many : 11≤(physicalZeroSites b).card) :
    ∃ i : Fin 18,b i≠0 ∧ nodes A i≠0 ∧
      (∀ j < i,b j≠0 → nodes A j=0) ∧ 6≤(originalInternalRawBefore b i).card :=
  actual_entire_raw_earliest_living_nonzero_has_six_raw strict ho
    (actual_eleven_total_zeros_force_entire_raw strict ho many)

#print axioms actual_minimum_high_zero_forces_entire_raw
#print axioms actual_eleven_total_zeros_force_entire_raw
#print axioms actual_entire_raw_earliest_living_nonzero_has_six_raw
#print axioms actual_eleven_total_zeros_earliest_living_nonzero_has_six_raw

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
