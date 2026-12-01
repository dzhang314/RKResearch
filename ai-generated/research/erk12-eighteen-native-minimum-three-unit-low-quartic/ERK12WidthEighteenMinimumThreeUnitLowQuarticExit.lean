module
public import ERK12WidthEighteenMinimumQuinticPairedSilence
public import ERK12WidthEighteenMinimumRankTwoSmallQuartic

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Module
open scoped Matrix
noncomputable section

variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

private theorem minimum_reflected_clock_expansion (w : Fin 18→K) :
    diag (reflectedClock A) w=w-diag (nodes A) w := by
  funext i
  simp only [diag_apply,Pi.sub_apply]
  change ((1:K)-nodes A i)*w i=_
  ring

/-- Four distinct live off-unit h marks alone suffice for the
actual rank-three head exclusion, even with only six scored
off-unit coordinates (the three-unit chart). -/
theorem actual_minimum_rank_three_four_marks_false
    (strict : ∀ i k,i ≤ k → A i k=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=6)
    {t : Fin 18} (D : MinimumAlignedDelayed A b t) (F : MinimumDelayedVisibleGrowth A b t)
    {U : Submodule K (Fin 18→K)} {w : Fin 18→K}
    (Head : MinimumLiveHead A 3 U w) (core : zeroSpace A 3≤U)
    (T : Finset K) (four : 4≤T.card)
    (active : ∀ a∈T,∃ i : Fin 18,b i≠0 ∧ nodes A i≠1 ∧ quadraticSeed A b i≠0 ∧
      reflectedClock A i=a) : False := by
  obtain ⟨_,w4,cw4,outside⟩ := actual_minimum_rank_three_quartic_reads strict ho f6 Head core
  have yw4 : diag (reflectedClock A) w∈zeroSpace A 4 := by
    rw [minimum_reflected_clock_expansion]
    exact (zeroSpace A 4).sub_mem w4 cw4
  have silent := actual_minimum_quintic_spare_paired_quartic_silent strict ho f6 D F Head T four
    active w w4 yw4
  exact outside (actual_minimum_silent_sextic_in_core strict ho F Head
    (zeroSpace_mono A (by decide : 4≤6) w4) silent)

/-- For a genuine clock-closed subspace of true quartics, every
element is pointwise h-silent. Unlike the older seven-score
adapter, this hypothesis is only on four living h marks. -/
theorem actual_minimum_clock_stable_quartic_four_marks_silent
    (strict : ∀ i k,i ≤ k → A i k=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=6)
    {t : Fin 18} (D : MinimumAlignedDelayed A b t) (F : MinimumDelayedVisibleGrowth A b t)
    {r : ℕ} {U : Submodule K (Fin 18→K)} {w : Fin 18→K}
    (Head : MinimumLiveHead A r U w) (inside : U≤zeroSpace A 4)
    (T : Finset K) (four : 4≤T.card)
    (active : ∀ a∈T,∃ i : Fin 18,b i≠0 ∧ nodes A i≠1 ∧ quadraticSeed A b i≠0 ∧
      reflectedClock A i=a) : ∀ v∈U,∀i,quadraticSeed A b i*v i=0 := by
  intro v hv
  have cv : diag (nodes A) v∈U := Head.stable (Submodule.mem_map_of_mem hv)
  have yv : diag (reflectedClock A) v∈zeroSpace A 4 := by
    rw [minimum_reflected_clock_expansion]
    exact (zeroSpace A 4).sub_mem (inside hv) (inside cv)
  exact actual_minimum_quintic_spare_paired_quartic_silent strict ho f6 D F Head T four active v
    (inside hv) yv

/-- In the actual rank-two head chart, four live active labels
also suffice to exclude the rank-three quartic. -/
theorem actual_minimum_rank_two_four_marks_small_quartic_false
    (strict : ∀ i k,i ≤ k → A i k=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=6)
    {t : Fin 18} (D : MinimumAlignedDelayed A b t) (F : MinimumDelayedVisibleGrowth A b t)
    {U : Submodule K (Fin 18→K)} {w : Fin 18→K}
    (Head : MinimumLiveHead A 2 U w) (core : zeroSpace A 3≤U) (f4 : WidthPureRank A 4=3)
    (T : Finset K) (four : 4≤T.card)
    (active : ∀ a∈T,∃ i : Fin 18,b i≠0 ∧ nodes A i≠1 ∧ quadraticSeed A b i≠0 ∧
      reflectedClock A i=a) : False := by
  obtain ⟨dU,d3,caseSplit⟩ := actual_minimum_rank_two_quartic_geometry strict ho f6 Head core
  obtain ⟨equal,gen⟩ : zeroSpace A 4=U ∧
      zeroSpace A 3⊔(zeroSpace A 3).map (diag (nodes A))=U := by
    rcases caseSplit with small|large
    · exact small
    · have impossible := f4.symm.trans large.1
      omega
  have quiet := actual_minimum_clock_stable_quartic_four_marks_silent strict ho f6 D F Head
    equal.ge T four active
  have paid (x : Fin 18→K) (hx : x∈zeroSpace A 3) (y : Fin 18→K) (hy : y∈zeroSpace A 3) :
      x*y∈U := by
    have prod := zeroSpace_mul hx hy
    refine actual_minimum_silent_sextic_in_core strict ho F Head prod (fun i=>?_ )
    rw [Pi.mul_apply,←mul_assoc,quiet x (core hx) i,zero_mul]
  have closed := clock_shift_sup_mul_closed gen Head.stable paid
  exact no_rank_three_clock_core_at_order_ten strict ho (by decide) U Head.stable equal dU d3 closed

#print axioms actual_minimum_rank_three_four_marks_false
#print axioms actual_minimum_clock_stable_quartic_four_marks_silent
#print axioms actual_minimum_rank_two_four_marks_small_quartic_false

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
