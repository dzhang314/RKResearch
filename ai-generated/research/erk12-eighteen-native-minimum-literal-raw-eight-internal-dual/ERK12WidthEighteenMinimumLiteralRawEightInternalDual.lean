module
public import ERK12WidthEighteenMinimumLiteralRawLivingDual
public import ERK12WidthEighteenMinimumInternalRawKernel
public import RKCert.ReviewedNative.ClockBlockDetection
import Mathlib.Tactic.NormNum

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Module RKCert.Endpoint
open scoped Matrix
noncomputable section

variable {K : Type*} [Field K]

/-- Actual supported E6 dual after masking only the internal raw
positions. Original origin is allowed even if it has zero weight. -/
def minimumLiteralAllowedDual (A : Matrix (Fin 18) (Fin 18) K)
    (b : Fin 18→K) : Submodule K (Fin 18→K) :=
  annih (treeSpace A 6)⊓ghostSpace (ghostIndicator (minimumInternalMaskWeights b))

def OriginalAllowedClockSingleton (A : Matrix (Fin 18) (Fin 18) K)
    (b : Fin 18→K) (p : Fin 18) : Prop :=
  ∀ i : Fin 18,(i=0 ∨ b i≠0) → nodes A i=nodes A p → i=p

theorem minimum_internal_mask_nonzero_iff (b : Fin 18→K) (i : Fin 18) :
    minimumInternalMaskWeights b i≠0 ↔ i=0 ∨ b i≠0 := by
  classical
  by_cases oi : i=0 <;> simp [minimumInternalMaskWeights,oi]

theorem original_clock_eq_of_reflected_eq
    {A : Matrix (Fin 18) (Fin 18) K} {i j : Fin 18}
    (eq : reflectedClock A i=reflectedClock A j) : nodes A i=nodes A j := by
  have e := congrArg (fun x : K=>1-x) eq
  simpa only [reflectedClock,Pi.sub_apply,Pi.one_apply,sub_sub_cancel] using e

variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

theorem original_allowed_singleton_read_zero
    (stable : (minimumLiteralAllowedDual A b).map (diag (reflectedClock A))≤minimumLiteralAllowedDual A b)
    {p : Fin 18} (single : OriginalAllowedClockSingleton A b p)
    {w : Fin 18→K} (hw : w∈minimumLiteralAllowedDual A b) :
    w p=0 := by
  classical
  let m := blockMask (reflectedClock A) (reflectedClock A p) w
  have lift : MaskInvariant (reflectedClock A) (minimumLiteralAllowedDual A b) :=
    clock_mask_invariant (fun _ hu=>stable (Submodule.mem_map_of_mem hu))
  have mIn : m∈minimumLiteralAllowedDual A b := lift (reflectedClock A p) w hw
  have exactM : m=w p • coordinate (K:=K) p := by
    funext i
    by_cases ip : i=p
    · subst i
      simp [m,blockMask,coordinate,smul_eq_mul]
    · by_cases allowed : i=0 ∨ b i≠0
      · have different : reflectedClock A i≠reflectedClock A p :=
          fun eq=>ip (single i allowed (original_clock_eq_of_reflected_eq eq))
        change (if reflectedClock A i=reflectedClock A p then w i else 0)=
          (w p • coordinate (K:=K) p) i
        rw [if_neg different]
        simp [coordinate,ip]
      · have z : minimumInternalMaskWeights b i=0 := by
          by_contra nz
          exact allowed ((minimum_internal_mask_nonzero_iff b i).mp nz)
        have ws : w∈ghostSpace (ghostIndicator (minimumInternalMaskWeights b)) :=
          (Submodule.mem_inf.mp hw).2
        have wz := ghost_indicator_kernel_zero_on_raw ws z
        simp [m,blockMask,wz,coordinate,ip]
  have mass := mem_annih.mp (Submodule.mem_inf.mp mIn).1 _ (one_mem_treeSpace A 6)
  rw [exactM,row_apply,dotProduct_comm,←row_apply,map_smul,row_coordinate] at mass
  simpa using mass

variable [CharZero K]

/-- The allowed row space is genuinely invariant, including the
original origin read. The only extra unit-model calculation at
that possibly raw origin is its literal zero clock. -/
theorem actual_minimum_literal_raw_allowed_dual_invariant
    (strict : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=6)
    {t : Fin 18} (last : LastActive b t) (axis : coordinate (K:=K) t∈treeSpace A 6)
    (raw : zeroSpace A 6≤ghostSpace b) :
    (minimumLiteralAllowedDual A b).map (diag (reflectedClock A))≤minimumLiteralAllowedDual A b := by
  classical
  let L := minimumLiteralAllowedDual A b
  let a := minimumInternalMaskWeights b
  obtain ⟨terminal,_,model⟩ := actual_minimum_literal_axis_entire_raw_model strict ho f6 last axis raw
  have c0 : nodes A 0=0 := by
    simp [nodes,Matrix.mulVec,dotProduct,fun j=>strict 0 j (Fin.zero_le j)]
  have m0 : unitSixModel A (0:Fin 18)=0 := by
    rw [unitSixModel_at]
    dsimp only
    rw [c0,zero_mul]
  have ordinary : L.map (diag (nodes A))≤L := by
    rintro _ ⟨w,hw,rfl⟩
    change w∈(annih (treeSpace A 6)⊓ghostSpace (ghostIndicator a) :
      Submodule K (Fin 18→K)) at hw
    obtain ⟨ann,supp⟩ := Submodule.mem_inf.mp hw
    have pure (v : Fin 18→K) (hv : v∈zeroSpace A 6) : row (diag (nodes A) w) v=0 := by
      simp only [row_apply,dotProduct,diag_apply]
      apply Finset.sum_eq_zero
      intro i _
      by_cases ai : a i=0
      · rw [ghost_indicator_kernel_zero_on_raw supp ai,mul_zero,zero_mul]
      · have allowed := (minimum_internal_mask_nonzero_iff b i).mp ai
        have vi : v i=0 := by
          rcases allowed with origin|live
          · subst i
            exact LinearMap.mem_ker.mp (origin_zeroSpace strict 6 hv)
          · exact (mul_eq_zero.mp (mem_ghostSpace.mp (raw hv) i)).resolve_left live
        rw [vi,mul_zero]
    have delta : row w (diag (nodes A) (unitSixModel A)-unitSixModel A)=0 := by
      simp only [row_apply,dotProduct,Pi.sub_apply,diag_apply]
      apply Finset.sum_eq_zero
      intro i _
      by_cases ai : a i=0
      · rw [ghost_indicator_kernel_zero_on_raw supp ai,zero_mul]
      · rcases (minimum_internal_mask_nonzero_iff b i).mp ai with origin|live
        · subst i
          rw [m0,mul_zero,sub_self,mul_zero]
        · rw [model i live]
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
    have coeff (d : Fin 7→K) : row (diag (nodes A) w) (coeffEval A 6 d)=0 := by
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
      obtain ⟨_,⟨d,rfl⟩,p,hp,rfl⟩ := Submodule.mem_sup.mp hv
      rw [map_add,coeff,pure p hp,add_zero]
    · intro i
      rw [diag_apply,mul_left_comm,mem_ghostSpace.mp supp i,mul_zero]
  rintro _ ⟨v,hv,rfl⟩
  have e : diag (reflectedClock A) v=v-diag (nodes A) v := by
    funext i
    simp only [diag_apply,reflectedClock,Pi.sub_apply,Pi.one_apply,sub_mul,one_mul]
  rw [e]
  exact L.sub_mem hv (ordinary (Submodule.mem_map_of_mem hv))

/-- Eight internal zeros pay rank two on their literal dual mask
and rank three on its allowed complement, independently of the
original weight at physical origin. -/
theorem actual_minimum_literal_raw_eight_allowed_dual_ranks
    (strict : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=6)
    (raw : zeroSpace A 6≤ghostSpace b) (eight : ((physicalZeroSites b).erase 0).card=8) :
    finrank K (minimumLiteralAllowedDual A b)=3 ∧
      finrank K ((annih (treeSpace A 6)).map (diag (ghostIndicator (minimumInternalMaskWeights b))))=2 := by
  let a := minimumInternalMaskWeights b
  let W := annih (treeSpace A 6)
  have wd := finrank_annih (treeSpace A 6)
  rw [Fintype.card_fin] at wd
  change WidthTreeRank A 6+finrank K W=18 at wd
  rw [(actual_width_eighteen_frame strict ho).numerical6,f6] at wd
  have mask := ghost_inf_masked_annihilator_rank a (treeSpace A 6)
  change finrank K (ghostSpace (minimumInternalMaskWeights b)⊓treeSpace A 6 :
    Submodule K (Fin 18→K)) + finrank K (W.map (diag (ghostIndicator a))) =
      finrank K (ghostSpace (minimumInternalMaskWeights b)) at mask
  rw [←actual_anchored_raw_six_eq_internal_mask strict ho,inf_eq_left.mpr raw,
    finrank_ghostSpace_eq_card,minimum_internal_raw_mask_zero_sites,eight] at mask
  change WidthPureRank A 6+finrank K (W.map (diag (ghostIndicator a)))=8 at mask
  rw [f6] at mask
  have dim := weighted_image_add_ghost_rank (ghostIndicator a) W
  change finrank K (W.map (diag (ghostIndicator a)))+
    finrank K (minimumLiteralAllowedDual A b)=finrank K W at dim
  refine ⟨by omega,?_⟩
  change finrank K (W.map (diag (ghostIndicator a)))=2
  omega

#print axioms original_allowed_singleton_read_zero
#print axioms actual_minimum_literal_raw_allowed_dual_invariant
#print axioms actual_minimum_literal_raw_eight_allowed_dual_ranks

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
