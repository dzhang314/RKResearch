module
public import ERK12WidthEighteenMinimumLiveHead

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Module
open scoped Matrix
noncomputable section

variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18 → K}

omit [CharZero K] in
private theorem c_preserves_raw {v : Fin 18→K}
    (raw : v∈ghostSpace b) : diag (nodes A) v∈ghostSpace b := by
  apply mem_ghostSpace.mpr
  intro i
  have z := mem_ghostSpace.mp raw i
  rw [diag_apply,mul_left_comm,z,mul_zero]

/-- Stability here means equality of actual raw kernels, not
clock stability of the full F6 (the latter is already impossible). -/
theorem actual_minimum_stable_raw_kernel_rank_le_three
    (strict : ∀ i k,i≤k → A i k=0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6=6)
    (same : (zeroSpace A 5 ⊓ ghostSpace b : Submodule K (Fin 18→K))=
      zeroSpace A 6 ⊓ ghostSpace b) :
    WidthGhostRank A b 5≤3 := by
  let H : Submodule K (Fin 18→K) := zeroSpace A 5 ⊓ ghostSpace b
  obtain ⟨r,U,w,F⟩ := actual_minimum_live_head strict ho f6
  have stable : H.map (diag (nodes A))≤H := by
    rintro _ ⟨v,hv,rfl⟩
    obtain ⟨five,raw⟩ := Submodule.mem_inf.mp hv
    change diag (nodes A) v∈zeroSpace A 5 ⊓ ghostSpace b
    rw [same]
    exact Submodule.mem_inf.mpr ⟨diag_zeroSpace A 5 five,c_preserves_raw raw⟩
  have e := Submodule.finrank_mono (F.maximal H stable inf_le_left)
  have d := F.rank
  have p := F.lengthLower
  change WidthGhostRank A b 5≤finrank K U at e
  omega

/-- The only growing raw increment is one. In that case the weighted
actual quintic image is the full weighted sextic image and is
clock-invariant, even though full F6 is not. -/
theorem actual_minimum_growing_raw_weighted_image
    (strict : ∀ i k,i≤k → A i k=0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6=6) (grow : WidthGhostRank A b 5<WidthGhostRank A b 6) :
    WidthGhostRank A b 6=WidthGhostRank A b 5+1 ∧
    (zeroSpace A 6).map (diag b)=(zeroSpace A 5).map (diag b) ∧
    ((zeroSpace A 5).map (diag b)).map (diag (nodes A))≤(zeroSpace A 5).map (diag b) := by
  let L := (zeroSpace A 5).map (diag b)
  let M := (zeroSpace A 6).map (diag b)
  have l5 := weighted_image_add_ghost_rank b (zeroSpace A 5)
  have l6 := weighted_image_add_ghost_rank b (zeroSpace A 6)
  change finrank K L+WidthGhostRank A b 5=WidthPureRank A 5 at l5
  change finrank K M+WidthGhostRank A b 6=WidthPureRank A 6 at l6
  have f5 := actual_width18_quintic_pure_rank_five strict ho
  have inc : L≤M := Submodule.map_mono (zeroSpace_mono A (by decide))
  have d := Submodule.finrank_mono inc
  have exactGrow : WidthGhostRank A b 6=WidthGhostRank A b 5+1 := by omega
  have images : M=L := (Submodule.eq_of_le_of_finrank_le inc (by omega)).symm
  refine ⟨exactGrow,images,?_⟩
  rintro _ ⟨_,⟨v,hv,rfl⟩,rfl⟩
  rw [show diag (nodes A) (diag b v)=diag b (diag (nodes A) v) from by
    funext i
    simp only [diag_apply]
    ac_rfl]
  change diag b (diag (nodes A) v)∈L
  rw [←images]
  exact Submodule.mem_map_of_mem (diag_zeroSpace A 5 hv)

#print axioms actual_minimum_stable_raw_kernel_rank_le_three
#print axioms actual_minimum_growing_raw_weighted_image

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
