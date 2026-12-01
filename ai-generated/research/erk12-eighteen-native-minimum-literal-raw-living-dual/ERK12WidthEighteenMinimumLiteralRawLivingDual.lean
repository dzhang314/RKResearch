module
public import ERK12WidthEighteenMinimumLiteralAxisEntireRaw
public import ERK12WidthEighteenMinimumUnitAxis
import Mathlib.Tactic.NormNum

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Module
open scoped Matrix
noncomputable section

variable {K : Type*} [Field K]

/-- Rows of the true numerical E6 dual supported on living original
physical slots. The second factor kills every zero-weight coordinate. -/
def minimumLiteralLivingDual (A : Matrix (Fin 18) (Fin 18) K)
    (b : Fin 18→K) : Submodule K (Fin 18→K) :=
  annih (treeSpace A 6)⊓ghostSpace (ghostIndicator b)

theorem ghost_indicator_kernel_zero_on_raw {b w : Fin 18→K}
    (supp : w∈ghostSpace (ghostIndicator b)) {i : Fin 18} (raw : b i=0) :
    w i=0 := by
  have h := mem_ghostSpace.mp supp i
  rw [show ghostIndicator b i=1 by simp [ghostIndicator,raw],one_mul] at h
  exact h

variable [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

/-- In the original entirely raw literal-axis chart, the full
living-only E6 dual is clock-invariant. The seventh scalar power
already pairs to zero there by the actual unit-model relation. -/
theorem actual_minimum_literal_raw_living_dual_clock_invariant
    (strict : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=6)
    {t : Fin 18} (last : LastActive b t) (axis : coordinate (K:=K) t∈treeSpace A 6)
    (raw : zeroSpace A 6≤ghostSpace b) :
    (minimumLiteralLivingDual A b).map (diag (nodes A))≤minimumLiteralLivingDual A b := by
  classical
  obtain ⟨terminal,_,model⟩ := actual_minimum_literal_axis_entire_raw_model strict ho f6 last axis raw
  rintro _ ⟨w,hw,rfl⟩
  change w∈(annih (treeSpace A 6)⊓ghostSpace (ghostIndicator b) : Submodule K (Fin 18→K)) at hw
  obtain ⟨ann,supp⟩ := Submodule.mem_inf.mp hw
  have base (i : Fin 18) (bi : b i=0) : w i=0 := ghost_indicator_kernel_zero_on_raw supp bi
  have pure (v : Fin 18→K) (hv : v∈zeroSpace A 6) : row (diag (nodes A) w) v=0 := by
    simp only [row_apply,dotProduct,diag_apply]
    apply Finset.sum_eq_zero
    intro i _
    by_cases bi : b i=0
    · rw [base i bi,mul_zero,zero_mul]
    · have vi : v i=0 := (mul_eq_zero.mp (mem_ghostSpace.mp (raw hv) i)).resolve_left bi
      rw [vi,mul_zero]
  have delta : row w (diag (nodes A) (unitSixModel A)-unitSixModel A)=0 := by
    simp only [row_apply,dotProduct,Pi.sub_apply,diag_apply]
    apply Finset.sum_eq_zero
    intro i _
    by_cases bi : b i=0
    · rw [base i bi,zero_mul]
    · rw [model i bi]
      by_cases isTerm : i=t
      · subst i
        rw [terminal,one_mul,sub_self,mul_zero]
      · simp [coordinate,isTerm]
  rw [actual_unitSix_clock_delta_split,map_add,map_smul,
    mem_annih.mp ann _ (coeffEval_mem_treeSpace A 6 _),add_zero,smul_eq_mul] at delta
  have top : row w (normTree A (clockTree 7))=0 :=
    (mul_eq_zero.mp delta).resolve_left (by norm_num)
  have clockPay (k : ℕ) (hk : k≤7) : row w (normTree A (clockTree k))=0 := by
    by_cases topGrade : k=7
    · simpa only [topGrade] using top
    · let j : Fin 7 := ⟨k,by omega⟩
      have paid := coeffEval_mem_treeSpace A 6 (Pi.single j (1:K))
      rw [coeffEval_single] at paid
      exact mem_annih.mp ann _ paid
  have coeff (a : Fin 7→K) : row (diag (nodes A) w) (coeffEval A 6 a)=0 := by
    rw [row_diag,coeffEval_apply,map_sum,map_sum]
    apply Finset.sum_eq_zero
    intro j _
    have step : diag (nodes A) (normTree A (clockTree j.val))=normTree A (clockTree (j.val+1)) := by
      rw [normTree_clockTree A j.val,normTree_clockTree A (j.val+1)]
      funext i
      rw [diag_apply,pow_succ]
      exact mul_comm _ _
    rw [map_smul,map_smul,step,clockPay _ (by have := j.isLt; omega),smul_zero]
  apply Submodule.mem_inf.mpr
  refine ⟨mem_annih.mpr ?_,mem_ghostSpace.mpr ?_⟩
  · intro v hv
    rw [treeSpace_coeff_sup ho (by decide : 7≤12)] at hv
    obtain ⟨_,⟨a,rfl⟩,p,hp,rfl⟩ := Submodule.mem_sup.mp hv
    rw [map_add,coeff,pure p hp,add_zero]
  · intro i
    rw [diag_apply,mul_left_comm,mem_ghostSpace.mp supp i,mul_zero]

/-- Exact rank of the supported living dual. Raw numerical
sextic equals the original raw pure sextic in this chart. -/
theorem actual_minimum_literal_raw_living_dual_rank
    (strict : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=6)
    {t : Fin 18} (last : LastActive b t) (axis : coordinate (K:=K) t∈treeSpace A 6)
    (raw : zeroSpace A 6≤ghostSpace b) :
    finrank K (minimumLiteralLivingDual A b)+(physicalZeroSites b).card=11 := by
  let W := annih (treeSpace A 6)
  have wd := finrank_annih (treeSpace A 6)
  rw [Fintype.card_fin] at wd
  change WidthTreeRank A 6+finrank K W=18 at wd
  rw [(actual_width_eighteen_frame strict ho).numerical6,f6] at wd
  have mask := ghost_inf_masked_annihilator_rank b (treeSpace A 6)
  rw [actual_minimum_literal_axis_raw_origin_free strict ho f6 last axis,
    inf_eq_left.mpr raw,finrank_ghostSpace_eq_card] at mask
  change WidthPureRank A 6+finrank K (W.map (diag (ghostIndicator b)))=(physicalZeroSites b).card at mask
  rw [f6] at mask
  have rank := weighted_image_add_ghost_rank (ghostIndicator b) W
  change finrank K (W.map (diag (ghostIndicator b)))+
    finrank K (minimumLiteralLivingDual A b)=finrank K W at rank
  omega

#print axioms actual_minimum_literal_raw_living_dual_clock_invariant
#print axioms actual_minimum_literal_raw_living_dual_rank

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
