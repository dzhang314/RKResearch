module
public import ERK12WidthEighteenMinimumResidualRawStrata
public import ERK12WidthEighteenRawOriginSelection

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Module Polynomial
open scoped Matrix
noncomputable section

variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

/-- When the paid raw-coordinate capacity is exactly saturated, the
annihilator rows that vanish on all ghosts are precisely the **actual**
weighted pure quintic. This is a physical support statement and does
not replace the numerical or pure columns by a smaller tableau. -/
theorem actual_minimum_saturated_original_mask_paid_kernel
    (strict : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6=6)
    (sat : finrank K (ghostSpace b⊓treeSpace A 6 : Submodule K (Fin 18→K))+
      WidthGhostRank A b 5=(physicalZeroSites b).card) :
    finrank K ((annih (treeSpace A 6)).map (diag (ghostIndicator b)))=WidthGhostRank A b 5 ∧
      (annih (treeSpace A 6)⊓ghostSpace (ghostIndicator b) : Submodule K (Fin 18→K))=
        (zeroSpace A 5).map (diag b) := by
  let W := annih (treeSpace A 6)
  let L := (zeroSpace A 5).map (diag b)
  let Q := ghostSpace (ghostIndicator b)
  let R := W.map (diag (ghostIndicator b))
  have mask := ghost_inf_masked_annihilator_rank b (treeSpace A 6)
  rw [finrank_ghostSpace_eq_card] at mask
  have exactMask : finrank K R=WidthGhostRank A b 5 := by
    change finrank K (ghostSpace b⊓treeSpace A 6 : Submodule K (Fin 18→K))+
      finrank K R=(physicalZeroSites b).card at mask
    omega
  have inW : L≤W := paid_pure_weighted_image (m:=5) (n:=6) ho (by decide)
  have inQ : L≤Q := by
    rintro _ ⟨v,_,rfl⟩
    exact diag_b_image_avoids_ghost_mask b v
  have d := finrank_annih (treeSpace A 6)
  rw [Fintype.card_fin] at d
  change WidthTreeRank A 6+finrank K W=18 at d
  rw [(actual_width_eighteen_frame strict ho).numerical6,f6] at d
  have debit := weighted_image_add_ghost_rank (ghostIndicator b) W
  change finrank K R+finrank K (W⊓Q : Submodule K (Fin 18→K))=finrank K W at debit
  have paid := weighted_image_add_ghost_rank b (zeroSpace A 5)
  change finrank K L+WidthGhostRank A b 5=WidthPureRank A 5 at paid
  rw [actual_width18_quintic_pure_rank_five strict ho] at paid
  exact ⟨exactMask,(Submodule.eq_of_le_of_finrank_le (le_inf inW inQ) (by omega)).symm⟩

/-- Seven stable raw weights force an actual raw Legendre origin,
rank-three raw masked dual, and exact weighted-quintic living kernel.
This is a reduction of a still hypothetical branch, not a proof
that such a seven-raw tableau exists or is impossible. -/
theorem actual_minimum_stable_seven_saturated_origin
    (strict : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6=6)
    (same : (zeroSpace A 5⊓ghostSpace b : Submodule K (Fin 18→K))=
      zeroSpace A 6⊓ghostSpace b)
    (seven : (physicalZeroSites b).card=7) :
    b 0=0 ∧
    finrank K (ghostSpace b⊓treeSpace A 6 : Submodule K (Fin 18→K))=4 ∧
    finrank K ((annih (treeSpace A 6)).map (diag (ghostIndicator b)))=3 ∧
    (annih (treeSpace A 6)⊓ghostSpace (ghostIndicator b) : Submodule K (Fin 18→K))=
      (zeroSpace A 5).map (diag b) ∧
    ∃ v : Fin 18→K, v∈ghostSpace b ∧ v∈treeSpace A 6 ∧ v 0=1 ∧
      v-evalNodes A (minimumLegendreSix K)∈zeroSpace A 6 := by
  have few := actual_minimum_stable_raw_high_census strict ho f6 same
  have three := (few.2.2 (by omega)).1
  have sameRank : WidthGhostRank A b 5=WidthGhostRank A b 6 :=
    congrArg (fun V : Submodule K (Fin 18→K)=>finrank K V) same
  have paid := actual_minimum_masked_raw_six_budget strict ho f6 b (fun _ h=>h)
  rw [finrank_ghostSpace_eq_card] at paid
  have cap := actual_width18_raw_numerical_origin_debt strict ho
  change finrank K (ghostSpace b⊓treeSpace A 6 : Submodule K (Fin 18→K))≤
    WidthGhostRank A b 6+1 at cap
  have four : finrank K (ghostSpace b⊓treeSpace A 6 : Submodule K (Fin 18→K))=4 := by omega
  obtain ⟨v,raw,paid6,v0,legendre⟩ :=
    actual_raw_six_unit_origin_of_rank_debit strict ho (by omega)
  have b0 := mem_ghostSpace.mp raw 0
  rw [v0,mul_one] at b0
  obtain ⟨mask,kernel⟩ :=
    actual_minimum_saturated_original_mask_paid_kernel strict ho f6 (by omega)
  exact ⟨b0,four,mask.trans three,kernel,v,raw,paid6,v0,legendre⟩

#print axioms actual_minimum_saturated_original_mask_paid_kernel
#print axioms actual_minimum_stable_seven_saturated_origin

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
