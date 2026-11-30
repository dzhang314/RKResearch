module
public import ERK12WidthEighteenAllRawQuintic
public import ERK12WidthEighteenVisibleQuinticKernel
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Module RKCert.Endpoint RKCert.OneEscape ERK11BudgetFive
open scoped Matrix
noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18 → K}

/-- Every true invariant quintic subspace is raw, origin-anchored,
and separately h-balanced at all literal old clock values. -/
theorem actual_sharp_invariant_quintic_subset_raw_core
    (strict : ∀ i j,i ≤ j → A i j=0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6=7)
    {U : Submodule K (Fin 18 → K)} (through : U ≤ zeroSpace A 5)
    (stable : U.map (diag (nodes A)) ≤ U) :
    U ≤ sharpRawAnchoredBalanced A b := by
  let Y := reflectedClock A
  let h := quadraticSeed A b
  have inverse : U.map (diag Y) ≤ U := by
    rintro _ ⟨v,j,rfl⟩
    have eq : diag Y v=v-diag (nodes A) v := by
      ext i
      simp only [Y,reflectedClock,diag_apply,Pi.sub_apply,Pi.one_apply]
      ring
    rw [eq]
    exact U.sub_mem j (stable (Submodule.mem_map_of_mem j))
  have mask := clock_mask_invariant (fun _ hv=>inverse (Submodule.mem_map_of_mem hv))
  intro v hv
  have raw : v ∈ ghostSpace b := by
    apply mem_ghostSpace.mpr
    intro i
    let u := blockMask Y (Y i) v
    have grade : u ∈ zeroSpace A 5 := through (mask (Y i) v hv)
    have inAnn : diag b u ∈ annih (treeSpace A 6) :=
      paid_pure_weighted_image (m:=5) (n:=6) ho (by decide) (Submodule.mem_map_of_mem grade)
    have only (j : Fin 18) (off : Y j≠Y i) : diag b u j=0 := by
      simp [diag_apply,u,blockMask,off]
    have zero := actual_sharp_no_one_clock_annihilator strict ho f6 inAnn only
    simpa [diag_apply,u,blockMask] using congrFun zero i
  have origin : v 0=0 := origin_zeroSpace strict 5 (through hv)
  apply mem_sharpRawAnchoredBalanced.mpr
  refine ⟨⟨raw,origin⟩,fun z=>?_⟩
  have blockGrade : blockMask Y z v ∈ treeSpace A 6 :=
    treeSpace_mono A (by decide : 5≤6)
      (zeroSpace_le_treeSpace A 5 (through (mask z v hv)))
  have read := (actual_sharp_E6_iff_h_marks strict ho f6 _).mp blockGrade (0:Fin 4)
  change row (reflectedHMark A b 0) (blockMask Y z v)=0 at read
  change clockCharge h Y v z=0
  rw [clockCharge]
  have same : clockPart Y z v=blockMask Y z v := by
    ext i
    by_cases atZ : Y i=z <;> simp [clockPart,blockMask,atZ]
  rw [same]
  simpa only [reflectedHMark,pow_zero,Module.End.one_eq_id,LinearMap.id_apply,h] using read

/-- The largest actual clock-invariant quintic subspace is an explicit
raw anchored zero-h-pool kernel, in either sharp visibility branch. -/
theorem actual_sharp_raw_core_inside_quintic
    (strict : ∀ i j,i ≤ j → A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=7) :
    sharpRawAnchoredBalanced A b ≤ zeroSpace A 5 := by
  by_cases allRaw : zeroSpace A 5 ≤ ghostSpace b
  · exact actual_sharp_all_raw_balanced_is_quintic strict ho f6 allRaw
  · have live : (zeroSpace A 5).map (diag b) ≠ ⊥ := by
      intro zero
      apply allRaw
      intro v hv
      have x : diag b v ∈ (zeroSpace A 5).map (diag b) := Submodule.mem_map_of_mem hv
      rw [zero,Submodule.mem_bot] at x
      exact x
    have into := actual_sharp_raw_balanced_le_sextic strict ho f6
    change sharpRawAnchoredBalanced A b ≤ zeroSpace A 6 ⊓ ghostSpace b at into
    rw [actual_sharp_visible_quintic_raw_kernel_stable strict ho f6 live] at into
    exact into.trans inf_le_left

theorem actual_sharp_one_head_over_exact_raw_core
    (strict : ∀ i j,i ≤ j → A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=7) :
    ∃ (r : ℕ) (w : Fin 18 → K),
      0 < r ∧ r ≤ 5 ∧ finrank K (sharpRawAnchoredBalanced A b)+r=5 ∧
      zeroSpace A 5=chain (diag (nodes A)) (sharpRawAnchoredBalanced A b) w r ∧
      sharpForwardClockSpread A=chain (diag (nodes A)) (sharpRawAnchoredBalanced A b) w (r+1) := by
  let C := diag (nodes A)
  let F := zeroSpace A 5
  let G := sharpRawAnchoredBalanced A b
  have f5 := actual_width18_quintic_pure_rank_five strict ho
  obtain ⟨rank,escape,_⟩ := actual_sharp_spill_spread_frame strict ho f6
  have small : finrank K (F ⊔ F.map C : Submodule K (Fin 18 → K)) ≤ finrank K F+1 := by
    change finrank K (sharpForwardClockSpread A) ≤ WidthPureRank A 5+1
    rw [rank,f5]
  obtain ⟨r,U,w,pos,stable,inside,maximal,head,_,_,dim⟩ := single_head small escape
  have into : U ≤ G := actual_sharp_invariant_quintic_subset_raw_core strict ho f6 inside stable
  have out : G ≤ U := maximal G sharp_raw_anchored_balanced_clock_invariant
    (actual_sharp_raw_core_inside_quintic strict ho f6)
  have same : U=G := le_antisymm into out
  rw [same] at head dim stable
  change WidthPureRank A 5=finrank K (sharpRawAnchoredBalanced A b)+r at dim
  have next : sharpForwardClockSpread A=chain C G w (r+1) := by
    change F ⊔ F.map C=_
    rw [head]
    exact clock_chain_next stable pos
  exact ⟨r,w,pos,by omega,by omega,head,next⟩

#print axioms actual_sharp_invariant_quintic_subset_raw_core
#print axioms actual_sharp_raw_core_inside_quintic
#print axioms actual_sharp_one_head_over_exact_raw_core

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
