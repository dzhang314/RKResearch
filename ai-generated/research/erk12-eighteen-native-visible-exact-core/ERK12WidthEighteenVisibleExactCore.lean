module
public import ERK12WidthEighteenSharpInvariantCore
public import ERK12WidthEighteenVisibleGhostCount

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen
open RKResearch Reverse Module Polynomial RKCert.Endpoint RKCert.OneEscape ERK11BudgetFive
open scoped Matrix Classical
noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18 → K}

/-- With a visible quintic pure direction, its exact physical raw
kernel is the genuine clock-invariant raw anchored core. This
does not assume that an individual same-clock raw row clears. -/
theorem actual_sharp_visible_quintic_raw_core
    (strict : ∀ i j,i ≤ j → A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=7)
    (live : (zeroSpace A 5).map (diag b) ≠ ⊥) :
    (zeroSpace A 5 ⊓ ghostSpace b : Submodule K (Fin 18 → K))=sharpRawAnchoredBalanced A b := by
  let H := zeroSpace A 5 ⊓ ghostSpace b
  have stable : H.map (diag (nodes A)) ≤ H := by
    rintro _ ⟨v,hv,rfl⟩
    change v ∈ (zeroSpace A 5 ⊓ ghostSpace b : Submodule K (Fin 18→K)) at hv
    have read := Submodule.mem_inf.mp hv
    have original : diag (nodes A) v ∈ (zeroSpace A 6 ⊓ ghostSpace b : Submodule K (Fin 18→K)) :=
      Submodule.mem_inf.mpr ⟨diag_zeroSpace A 5 read.1,diag_mem_ghostSpace _ read.2⟩
    rwa [actual_sharp_visible_quintic_raw_kernel_stable strict ho f6 live] at original
  have inGhost : sharpRawAnchoredBalanced A b ≤ ghostSpace b :=
    fun _ h=>(mem_sharpRawAnchoredBalanced.mp h).1.1
  exact le_antisymm (actual_sharp_invariant_quintic_subset_raw_core strict ho f6 inf_le_left stable)
    (le_inf (actual_sharp_raw_core_inside_quintic strict ho f6) inGhost)

/-- The genuine visible moving length is the weighted F5 rank,
not a rank of a chosen tableau quotient. Its two actual costs
bound the physical number of ghosts and active raw h labels. -/
theorem actual_sharp_visible_moving_head_rank
    (strict : ∀ i j,i ≤ j → A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=7)
    (live : (zeroSpace A 5).map (diag b) ≠ ⊥) :
    ∃ (r : ℕ) (w : Fin 18 → K),
      1 ≤ r ∧ r ≤ 4 ∧
      finrank K ((zeroSpace A 5).map (diag b))=r ∧
      finrank K (sharpRawAnchoredBalanced A b)+r=5 ∧
      zeroSpace A 5=chain (diag (nodes A)) (sharpRawAnchoredBalanced A b) w r ∧
      sharpForwardClockSpread A=chain (diag (nodes A)) (sharpRawAnchoredBalanced A b) w (r+1) ∧
      (physicalZeroSites b).card+2*r ≤ 10 ∧
      (sharpRawHClockSites A b).card+r ≤ 4 := by
  obtain ⟨r,w,r0,_,rk,pure,head⟩ := actual_sharp_one_head_over_exact_raw_core strict ho f6
  have core := actual_sharp_visible_quintic_raw_core strict ho f6 live
  have dims := weighted_image_add_ghost_rank b (zeroSpace A 5)
  rw [core] at dims
  change _+_ = WidthPureRank A 5 at dims
  rw [actual_width18_quintic_pure_rank_five strict ho] at dims
  obtain ⟨rawLabels,z,_⟩ := actual_sharp_visible_quintic_ghost_count strict ho f6 live
  change (sharpRawHClockSites A b).card+1 ≤ finrank K
    (zeroSpace A 5 ⊓ ghostSpace b : Submodule K (Fin 18→K)) at rawLabels
  change (physicalZeroSites b).card ≤ 2*finrank K
    (zeroSpace A 5 ⊓ ghostSpace b : Submodule K (Fin 18→K)) at z
  rw [core] at rawLabels z
  exact ⟨r,w,r0,by omega,by omega,rk,pure,head,by omega,by omega⟩

#print axioms actual_sharp_visible_quintic_raw_core
#print axioms actual_sharp_visible_moving_head_rank
end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
