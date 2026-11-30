module
public import ERK12WidthEighteenSpillSpread
public import ERK12WidthEighteenReverseBand
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Module RKCert.Endpoint
open scoped Matrix
noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18 → K}

omit [CharZero K] in
/-- If a codimension-one complement is erased, the upper and
lower images coincide. This is a genuine vector lift, not an
inference from comparing two numerical image dimensions. -/
theorem map_eq_of_erased_complement {V : Type*} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {F H : Submodule K V} {B : V →ₗ[K] V}
    (inc : F ≤ H) (step : finrank K H ≤ finrank K F+1)
    {x : V} (inH : x ∈ H) (offF : x ∉ F) (noRead : B x=0) :
    H.map B=F.map B := by
  have full : F ⊔ K ∙ x=H := Submodule.eq_of_le_of_finrank_le
    (sup_le inc ((Submodule.span_singleton_le_iff_mem _ _).mpr inH))
    (by rw [Submodule.finrank_sup_span_singleton offF]; exact step)
  apply le_antisymm ?_ (Submodule.map_mono inc)
  rintro _ ⟨v,hv,rfl⟩
  rw [←full] at hv
  obtain ⟨u,hu,z,hz,rfl⟩ := Submodule.mem_sup.mp hv
  obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hz
  rw [map_add,map_smul,noRead,smul_zero,add_zero]
  exact ⟨u,hu,rfl⟩

theorem actual_sharp_weighted_quintic_not_clock_invariant
    (strict : ∀ i j,i ≤ j → A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=7)
    (live : (zeroSpace A 5).map (diag b) ≠ ⊥) :
    ¬ ((zeroSpace A 5).map (diag b)).map (diag (nodes A)) ≤ (zeroSpace A 5).map (diag b) := by
  let L := (zeroSpace A 5).map (diag b)
  intro inv
  have mask := clock_mask_invariant (fun _ hv => inv (Submodule.mem_map_of_mem hv))
  apply live
  apply bot_unique
  intro v hv
  rw [Submodule.mem_bot]
  ext i
  let u := blockMask (nodes A) (nodes A i) v
  have into : L ≤ annih (treeSpace A 6) := paid_pure_weighted_image ho (by decide)
  have only (j) (off : reflectedClock A j ≠ reflectedClock A i) : u j=0 := by
    have ne : nodes A j ≠ nodes A i := by
      intro e
      apply off
      change (1:K)-nodes A j=1-nodes A i
      rw [e]
    simp [u,blockMask,ne]
  have zero := actual_sharp_no_one_clock_annihilator strict ho f6
    (into (mask (nodes A i) v hv)) only
  simpa [u,blockMask] using congrFun zero i

private theorem sharp_no_spill_of_image_eq
    (same : (zeroSpace A 6).map (diag b)=(sharpForwardClockSpread A).map (diag b)) :
    NoLivingSpill A b := by
  intro v pure
  have image : diag b v ∈ (zeroSpace A 6).map (diag b) := Submodule.mem_map_of_mem pure
  rw [same] at image
  obtain ⟨z,hz,read⟩ := image
  obtain ⟨u,hu,_,⟨w,hw,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hz
  refine ⟨u+w,(zeroSpace A 5).add_mem hu hw,-w,(zeroSpace A 5).neg_mem hw,?_⟩
  rw [←read]
  ext i
  simp only [diag_apply,Pi.add_apply,Pi.neg_apply,reflectedClock,Pi.sub_apply,Pi.one_apply]
  ring

/-- If the actual quintic pure image is nonzero, each of the two
actual codimension-one enlargements must be visible: the first
by no localized reverse annihilator, and the second by the
genuine spill exit. No new original raw pure direction is possible. -/
theorem actual_sharp_visible_quintic_raw_kernel_stable
    (strict : ∀ i j,i ≤ j → A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=7)
    (live : (zeroSpace A 5).map (diag b) ≠ ⊥) :
    (zeroSpace A 6 ⊓ ghostSpace b : Submodule K (Fin 18 → K))=
      zeroSpace A 5 ⊓ ghostSpace b := by
  let F := zeroSpace A 5
  let S := sharpForwardClockSpread A
  let H := zeroSpace A 6
  let B := diag b
  let C := diag (nodes A)
  have f5 := actual_width18_quintic_pure_rank_five strict ho
  have dimS := (actual_sharp_spill_spread_frame strict ho f6).1
  change finrank K S=6 at dimS
  have fs : F ≤ S := le_sup_left
  have sh : S ≤ H := sharpForwardClockSpread_le A
  have first : finrank K S ≤ finrank K F+1 := by
    change _ ≤ WidthPureRank A 5+1
    omega
  have second : finrank K H ≤ finrank K S+1 := by
    change WidthPureRank A 6 ≤ _
    omega
  have spill := (actual_width18_sharp_requires_spill_and_live_peers strict ho f6).1
  have inv := actual_sharp_weighted_quintic_not_clock_invariant strict ho f6 live
  apply le_antisymm ?_ (inf_le_inf (fs.trans sh) le_rfl)
  intro v hv
  obtain ⟨pure,raw⟩ := Submodule.mem_inf.mp hv
  apply Submodule.mem_inf.mpr
  refine ⟨?_,raw⟩
  by_contra outside
  have kill : B v=0 := raw
  by_cases inS : v ∈ S
  · have same := map_eq_of_erased_complement fs first inS outside kill
    apply inv
    rintro _ ⟨_,⟨u,hu,rfl⟩,rfl⟩
    have move : C u ∈ S :=
      (show F.map C ≤ S from le_sup_right) (Submodule.mem_map_of_mem hu)
    have read : B (C u) ∈ S.map B := Submodule.mem_map_of_mem move
    rw [same] at read
    have commute : C (B u)=B (C u) := by
      ext i
      simp only [C,B,diag_apply]
      exact mul_left_comm _ _ _
    rwa [commute]
  · apply spill
    exact sharp_no_spill_of_image_eq (map_eq_of_erased_complement sh second pure inS kill)

#print axioms map_eq_of_erased_complement
#print axioms actual_sharp_weighted_quintic_not_clock_invariant
#print axioms actual_sharp_visible_quintic_raw_kernel_stable

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
