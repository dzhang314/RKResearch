module
public import ERK12WidthEighteenMinimumInvariantAnnihilator
public import ERK12WidthEighteenMinimumRawGrowth

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Module RKCert.Endpoint.WeightedClock
open scoped Matrix
noncomputable section

variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18 → K}

/-- The genuine growing and visible aligned delayed chart has one
unit-supported weighted line, which completes the actual h band. -/
structure MinimumDelayedVisibleGrowth (A : Matrix (Fin 18) (Fin 18) K) (b : Fin 18→K)
    (t : Fin 18) : Prop where
  rawFive : WidthGhostRank A b 5=4
  rawSix : WidthGhostRank A b 6=5
  weightedEquality : (zeroSpace A 6).map (diag b)=(zeroSpace A 5).map (diag b)
  weightedRank : finrank K ((zeroSpace A 5).map (diag b))=1
  weightedTerminal : ∀v∈(zeroSpace A 5).map (diag b),v t=0→v=0
  weightedUnit : ∀v∈(zeroSpace A 5).map (diag b),∀i,nodes A i≠1→v i=0
  annihSplit : annih (treeSpace A 6)=
    weightedBand (reflectedClock A) (quadraticSeed A b) 4 ⊔ (zeroSpace A 5).map (diag b)

/-- The exact W split is proved from literal original ranks, not
from a model fit or an assumed common signed pool. -/
theorem actual_minimum_delayed_visible_growth
    (strict : ∀ i k,i≤k → A i k=0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6=6) {t : Fin 18}
    (F : MinimumAlignedDelayed A b t)
    (grow : WidthGhostRank A b 5<WidthGhostRank A b 6)
    (visible : (zeroSpace A 5).map (diag b)≠⊥) :
    MinimumDelayedVisibleGrowth A b t := by
  let W := annih (treeSpace A 6)
  let H := zeroAt W t
  let L := (zeroSpace A 5).map (diag b)
  obtain ⟨move,same,stable⟩ := actual_minimum_growing_raw_weighted_image strict ho f6 grow
  have lin : L≤W := paid_pure_weighted_image (m:=5) (n:=6) ho (by decide)
  obtain ⟨test,unit,rank⟩ := minimum_delayed_clock_invariant_annihilator_shape F lin stable
  change finrank K L≤1 at rank
  have weight : finrank K L=1 := by
    by_contra notOne
    exact visible (Submodule.finrank_eq_zero.mp (by omega : finrank K L=0))
  have f5 := actual_width18_quintic_pure_rank_five strict ho
  have ranks := weighted_image_add_ghost_rank b (zeroSpace A 5)
  change finrank K L+WidthGhostRank A b 5=WidthPureRank A 5 at ranks
  have dimW := finrank_annih (treeSpace A 6)
  rw [Fintype.card_fin] at dimW
  change WidthTreeRank A 6+finrank K W=18 at dimW
  rw [(actual_width_eighteen_frame strict ho).numerical6,f6] at dimW
  have hh : H=back A b 4 := F.measured.backFull.symm
  have hdim : finrank K H=4 := by rw [hh,(F.measured.flagExact 4 (by decide)).1]
  have int : H⊓L=⊥ := by
    apply bot_unique
    intro v vIn
    obtain ⟨vh,vl⟩ := Submodule.mem_inf.mp vIn
    exact (Submodule.mem_bot K).mpr (test v vl (mem_zeroAt.mp vh).2)
  have sum := Submodule.finrank_sup_add_finrank_inf_eq H L
  rw [int,finrank_bot,add_zero,hdim,weight] at sum
  have both : W=H⊔L := (Submodule.eq_of_le_of_finrank_le
    (sup_le inf_le_left lin) (by omega)).symm
  refine ⟨by omega,by omega,same,weight,test,unit,?_⟩
  rw [←F.hBand 4 (by decide),F.measured.backFull]
  exact both

#print axioms actual_minimum_delayed_visible_growth

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
