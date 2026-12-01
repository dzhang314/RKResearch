module
public import ERK12WidthEighteenMinimumLiteralRawEightStepThreeRankOne
public import RKCert.ReviewedNative.ClockBlockDetection

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Module RKCert.Endpoint
open scoped Matrix
noncomputable section

variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

/-- The actual marked step-two row determines the entire internal
raw support of all step-three rows: they vanish on every original
internal raw coordinate at any different numerical clock.
Physical origin is allowed and is explicitly not subjected to
this internal-mask statement. -/
theorem actual_minimum_literal_raw_eight_step_three_raw_only_marked_clock
    (strict : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=6)
    {t : Fin 18} (last : LastActive b t) (axis : coordinate (K:=K) t∈treeSpace A 6)
    (raw : zeroSpace A 6≤ghostSpace b) (eight : ((physicalZeroSites b).erase 0).card=8)
    {a : K} {v : Fin 18→K} (vTwo : v∈primitiveBack A b 2)
    (loud : originalAllowedBlockMass A b a v≠0) :
    ∀ w∈primitiveBack A b 3, ∀ i : Fin 18,i≠0 → b i=0 → nodes A i≠a → w i=0 := by
  classical
  let L := minimumLiteralAllowedDual A b
  let P := primitiveBack A b 3
  let U := L⊔P
  let y := reflectedClock A
  let Y := diag y
  let m := blockMask y (1-a) v
  let C := monomialCredit A b
  have ls : L.map Y≤L := actual_minimum_literal_raw_allowed_dual_invariant strict ho f6 last axis raw
  have ld : finrank K L=3 :=
    (actual_minimum_literal_raw_eight_allowed_dual_ranks strict ho f6 raw eight).1
  have ud : finrank K U≤4 :=
    actual_minimum_literal_raw_eight_step_three_relative_rank strict ho f6 last axis raw
  have vOut : v∉L := fun hv=>loud (original_allowed_dual_block_mass_zero ls a hv)
  have vP : v∈P := adjointFlag_le_succ C 2 vTwo
  have shape : L⊔(K ∙ v)=U := by
    apply Submodule.eq_of_le_of_finrank_le
      (sup_le (le_sup_left : L≤U)
        ((Submodule.span_singleton_le_iff_mem ..).mpr ((le_sup_right : P≤U) vP)))
    rw [Submodule.finrank_sup_span_singleton vOut,ld]
    exact ud
  have uv : U.map Y≤U := by
    rw [←shape,Submodule.map_sup]
    apply sup_le (ls.trans (le_sup_left : L≤L⊔(K ∙ v)))
    rintro _ ⟨z,hz,rfl⟩
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hz
    rw [map_smul,shape]
    exact U.smul_mem c ((le_sup_right : P≤U) (adjointFlag_clock C 2 (Submodule.mem_map_of_mem vTwo)))
  have mask : MaskInvariant y U := clock_mask_invariant
    (fun _ hv=>uv (Submodule.mem_map_of_mem hv))
  have mU : m∈U := mask _ _ ((le_sup_right : P≤U) vP)
  have mass : originalAllowedBlockMass A b a m=originalAllowedBlockMass A b a v := by
    unfold originalAllowedBlockMass
    apply Finset.sum_congr rfl
    intro i hi
    have same : y i=1-a := by
      change (1:K)-nodes A i=1-a
      rw [(mem_originalAllowedClockPool.mp hi).2]
    change (if y i=1-a then v i else 0)=v i
    rw [ite_eq_left same]
  have mOut : m∉L := by
    intro inside
    apply loud
    rw [←mass]
    exact original_allowed_dual_block_mass_zero ls a inside
  have masked : L⊔(K ∙ m)=U := by
    apply Submodule.eq_of_le_of_finrank_le
      (sup_le (le_sup_left : L≤U) ((Submodule.span_singleton_le_iff_mem ..).mpr mU))
    rw [Submodule.finrank_sup_span_singleton mOut,ld]
    exact ud
  intro w hw i originZero bi away
  have hwU : w∈U := (le_sup_right : P≤U) hw
  rw [←masked] at hwU
  obtain ⟨l,hl,z,hz,rfl⟩ := Submodule.mem_sup.mp hwU
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hz
  have lMask : l∈ghostSpace (ghostIndicator (minimumInternalMaskWeights b)) :=
    (Submodule.mem_inf.mp hl).2
  have ai : minimumInternalMaskWeights b i=0 := by simp [minimumInternalMaskWeights,originZero,bi]
  have l0 : l i=0 := ghost_indicator_kernel_zero_on_raw lMask ai
  have md : y i≠1-a := by
    intro e
    apply away
    change (1:K)-nodes A i=1-a at e
    simpa only [sub_sub_cancel] using congrArg (fun x : K=>1-x) e
  have m0 : m i=0 := by
    change (if y i=1-a then v i else 0)=0
    rw [ite_eq_right md]
  simp [l0,m0]

#print axioms actual_minimum_literal_raw_eight_step_three_raw_only_marked_clock

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
