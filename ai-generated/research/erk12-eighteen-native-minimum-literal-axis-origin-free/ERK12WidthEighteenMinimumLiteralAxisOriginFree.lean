module
public import ERK12WidthEighteenRawOriginSelection
public import ERK12WidthEighteenMinimumResidualRawStrata
public import ERK12WidthEighteenTerminalModel
import Mathlib.Tactic.NormNum

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Module Polynomial RKCert.Endpoint
open scoped Matrix
noncomputable section

variable {K : Type*} [Field K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

/-- The actual last active axis, if paid in E6, forces its clock
to be one by the pointwise first adjoint equation at that axis.
No vanishing global first seed or last-physical assumption is used. -/
theorem actual_last_active_E6_axis_is_unit
    (strict : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b)
    {t : Fin 18} (last : LastActive b t) (axis : coordinate (K:=K) t∈treeSpace A 6) :
    nodes A t=1 := by
  have a := reflectedStageRow_annih ho 6 0 (by decide)
  have h := mem_annih.mp a _ axis
  rw [row_coordinate] at h
  have b0 : reflectedStageWeight A b 0=b := by
    funext i
    simp [reflectedStageWeight]
  have m : (A.transpose *ᵥ b) t=0 := transpose_tail_zero strict last.after (i:=t) le_rfl
  rw [reflectedStageRow,b0] at h
  simp only [Nat.zero_add,Nat.cast_one,one_smul,Pi.sub_apply,reflectedStageWeight,pow_one,
    m,zero_sub,neg_eq_zero] at h
  exact (sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left last.live)).symm

variable [CharZero K]

/-- The original last active axis has the literal XD model, independently
of raw membership or global alignment. -/
theorem actual_last_active_E6_axis_model
    (strict : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b)
    {t : Fin 18} (last : LastActive b t) (axis : coordinate (K:=K) t∈treeSpace A 6) :
    coordinate (K:=K) t-(42*b t) • unitSixModel A∈zeroSpace A 6 := by
  have unit := actual_last_active_E6_axis_is_unit strict ho last axis
  have support (i : Fin 18) (off : nodes A i≠1) : coordinate (K:=K) t i=0 := by
    have different : i≠t := by
      rintro rfl
      exact off unit
    simp [coordinate,different]
  have h := actual_unit_clock_marker_model strict ho axis support
  rw [row_coordinate] at h
  exact h

/-- In the actual minimum literal-axis chart the numerical raw sextic
has no additional origin dimension. The shifted Legendre profile
would otherwise have two incompatible reads at the living unit axis. -/
theorem actual_minimum_literal_axis_raw_origin_free
    (strict : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6=6)
    {t : Fin 18} (last : LastActive b t) (axis : coordinate (K:=K) t∈treeSpace A 6) :
    (ghostSpace b⊓treeSpace A 6 : Submodule K (Fin 18→K))=zeroSpace A 6⊓ghostSpace b := by
  have inc : (zeroSpace A 6⊓ghostSpace b : Submodule K (Fin 18→K))≤
      ghostSpace b⊓treeSpace A 6 :=
    le_inf inf_le_right (inf_le_left.trans (zeroSpace_le_treeSpace A 6))
  have cap : finrank K (ghostSpace b⊓treeSpace A 6 : Submodule K (Fin 18→K))≤
      WidthGhostRank A b 6 := by
    by_contra! debit
    obtain ⟨v,raw,_,_,model⟩ := actual_raw_six_unit_origin_of_rank_debit strict ho debit
    have zero : v t=0 := (mul_eq_zero.mp (mem_ghostSpace.mp raw t)).resolve_left last.live
    have flat : WidthPureRank A 6≤WidthPureRank A 5+1 := by
      rw [f6,actual_width18_quintic_pure_rank_five strict ho]
    have value := live_grade_six_axis_kills_six_of_flat strict ho flat last.live axis model
    change v t-evalNodes A (minimumLegendreSix K) t=0 at value
    rw [zero,evalNodes_apply,actual_last_active_E6_axis_is_unit strict ho last axis,
      minimum_legendre_six_eval] at value
    norm_num at value
  exact (Submodule.eq_of_le_of_finrank_le inc cap).symm

/-- Literal-axis stable raw tableaux have at most six original
zero weights. The terminal axis paid here is the genuine last
active slot and no separate terminal visibility is assumed. -/
theorem actual_minimum_literal_axis_stable_at_most_six_zeros
    (strict : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6=6)
    {t : Fin 18} (last : LastActive b t) (axis : coordinate (K:=K) t∈treeSpace A 6)
    (same : (zeroSpace A 5⊓ghostSpace b : Submodule K (Fin 18→K))=
      zeroSpace A 6⊓ghostSpace b) :
    (physicalZeroSites b).card≤6 := by
  have cap := actual_minimum_masked_raw_six_budget strict ho f6 b (fun _ h=>h)
  rw [finrank_ghostSpace_eq_card,actual_minimum_literal_axis_raw_origin_free strict ho f6 last axis,
    ←same] at cap
  change (physicalZeroSites b).card≤WidthGhostRank A b 5+WidthGhostRank A b 5 at cap
  have small := actual_minimum_stable_raw_kernel_rank_le_three strict ho f6 same
  omega

#print axioms actual_last_active_E6_axis_is_unit
#print axioms actual_last_active_E6_axis_model
#print axioms actual_minimum_literal_axis_raw_origin_free
#print axioms actual_minimum_literal_axis_stable_at_most_six_zeros

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
