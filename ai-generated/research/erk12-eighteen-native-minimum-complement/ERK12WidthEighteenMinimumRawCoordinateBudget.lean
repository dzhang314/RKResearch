module
public import ERK12WidthEighteenMinimumInternalRawKernel

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Module
open scoped Matrix
noncomputable section

variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

/-- Each masked dual rank is paid by an actual raw quintic dimension.
The mask selects only genuine zero weights but can omit any of them.
No alignment, visibility, or stable/growing choice is needed. -/
theorem actual_minimum_masked_reverse_debit
    (strict : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6=6) (a : Fin 18→K)
    (selected : ∀ i,a i=0 → b i=0) :
    finrank K ((annih (treeSpace A 6)).map (diag (ghostIndicator a))) ≤
      WidthGhostRank A b 5 := by
  classical
  let W := annih (treeSpace A 6)
  let L := (zeroSpace A 5).map (diag b)
  let I := ghostIndicator a
  have inW : L≤W := paid_pure_weighted_image (m:=5) (n:=6) ho (by decide)
  have killed : L≤ghostSpace I := by
    rintro _ ⟨u,_,rfl⟩
    apply mem_ghostSpace.mpr
    intro i
    change (diag (ghostIndicator a) (diag b u)) i=0
    rw [ghostIndicator_row]
    by_cases ai : a i=0
    · simp [ghostRestrictRow,ai,diag_apply,selected i ai]
    · simp [ghostRestrictRow,ai]
  have wd := finrank_annih (treeSpace A 6)
  rw [Fintype.card_fin] at wd
  change WidthTreeRank A 6+finrank K W=18 at wd
  rw [(actual_width_eighteen_frame strict ho).numerical6,f6] at wd
  have paid := weighted_image_add_ghost_rank b (zeroSpace A 5)
  change finrank K L+WidthGhostRank A b 5=WidthPureRank A 5 at paid
  rw [actual_width18_quintic_pure_rank_five strict ho] at paid
  have cap := weighted_image_add_ghost_rank I W
  have inc := Submodule.finrank_mono (le_inf inW killed)
  change finrank K (W.map (diag I))≤WidthGhostRank A b 5
  omega

/-- Exact raw coordinates versus the masked numerical sextic. This
bound applies to every subset of the actual physical zero weights. -/
theorem actual_minimum_masked_raw_six_budget
    (strict : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6=6) (a : Fin 18→K)
    (selected : ∀ i,a i=0 → b i=0) :
    finrank K (ghostSpace a) ≤
      finrank K (ghostSpace a⊓treeSpace A 6 : Submodule K (Fin 18→K))+
        WidthGhostRank A b 5 := by
  have e := ghost_inf_masked_annihilator_rank a (treeSpace A 6)
  have d := actual_minimum_masked_reverse_debit strict ho f6 a selected
  omega

/-- Total physical-zero budget pays at most one origin direction.
The internal mask pays none and is the exact raw pure sextic kernel. -/
theorem actual_minimum_original_zero_budgets
    (strict : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6=6) :
    (physicalZeroSites b).card ≤ WidthGhostRank A b 5+WidthGhostRank A b 6+1 ∧
    ((physicalZeroSites b).erase 0).card ≤ WidthGhostRank A b 5+WidthGhostRank A b 6 := by
  classical
  have total := actual_minimum_masked_raw_six_budget strict ho f6 b (fun _ h=>h)
  rw [finrank_ghostSpace_eq_card] at total
  have origin := actual_width18_raw_numerical_origin_debt strict ho
  change finrank K (ghostSpace b⊓treeSpace A 6 : Submodule K (Fin 18→K))≤
    WidthGhostRank A b 6+1 at origin
  let a := minimumInternalMaskWeights b
  have selected (i : Fin 18) (z : a i=0) : b i=0 := by
    by_cases root : i=0
    · subst i
      simp [a,minimumInternalMaskWeights] at z
    · simpa [a,minimumInternalMaskWeights,root] using z
  have inner := actual_minimum_masked_raw_six_budget strict ho f6 a selected
  change finrank K (ghostSpace (minimumInternalMaskWeights b))≤
    finrank K (ghostSpace (minimumInternalMaskWeights b)⊓treeSpace A 6 :
      Submodule K (Fin 18→K))+WidthGhostRank A b 5 at inner
  rw [finrank_ghostSpace_eq_card,minimum_internal_raw_mask_zero_sites,
    ← actual_anchored_raw_six_eq_internal_mask strict ho] at inner
  change ((physicalZeroSites b).erase 0).card ≤
    WidthGhostRank A b 6+WidthGhostRank A b 5 at inner
  exact ⟨by omega,by omega⟩

#print axioms actual_minimum_masked_reverse_debit
#print axioms actual_minimum_masked_raw_six_budget
#print axioms actual_minimum_original_zero_budgets

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
