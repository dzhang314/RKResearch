module
public import ERK12WidthEighteenMinimumActiveRawSextic
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Module Polynomial RKCert.Endpoint RKCert.Endpoint.WeightedClock
open scoped Matrix Classical
noncomputable section

variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18 → K}

/-- Two actual active internal raw rows cannot share a clock when
the core is h-silent. Their own-clock two-coordinate balance would
be a genuine localized sextic in U, with nonzero h multiplication. -/
theorem actual_minimum_quiet_raw_active_distinct
    (strict : ∀ i k,i≤k → A i k=0) (ho : HasOrder 12 A b)
    {t : Fin 18} (F : MinimumDelayedVisibleGrowth A b t)
    {r : ℕ} {U : Submodule K (Fin 18→K)} {w : Fin 18→K}
    (Head : MinimumLiveHead A r U w) (quiet : ∀u∈U,∀i,quadraticSeed A b i*u i=0) :
    Set.InjOn (nodes A) {i | minimumInternalH A b i≠0} := by
  intro i hi j hj same
  by_contra different
  obtain ⟨i0,bi,ih⟩ := minimum_internal_h_active hi
  obtain ⟨j0,bj,jh⟩ := minimum_internal_h_active hj
  let h := quadraticSeed A b
  let y := reflectedClock A
  let v := h j•coordinate (K:=K) i-h i•coordinate j
  let Z := ghostSpace (minimumInternalMaskWeights b)
  have yi : y i=y j := by
    change (1:K)-nodes A i=1-nodes A j
    rw [same]
  have ownI : minimumInternalH A b i=h i := by
    simp [minimumInternalH,ghostRestrictRow,minimumInternalMaskWeights,i0,bi,h]
  have ownJ : minimumInternalH A b j=h j := by
    simp [minimumInternalH,ghostRestrictRow,minimumInternalMaskWeights,j0,bj,h]
  have rowI : coordinate (K:=K) i∈Z := minimum_internal_coordinate_in_mask i0 bi
  have rowJ : coordinate (K:=K) j∈Z := minimum_internal_coordinate_in_mask j0 bj
  have vZ : v∈Z := Z.sub_mem (Z.smul_mem _ rowI) (Z.smul_mem _ rowJ)
  have vAnn : v∈annih (weightedBand y (minimumInternalH A b) 4) := by
    apply mem_annih.mpr
    intro q hq
    obtain ⟨Q,_,rfl⟩ := mem_weightedBand.mp hq
    rw [row_apply,dotProduct_comm,←row_apply]
    change row (weightedEval y (minimumInternalH A b) Q)
      (h j•coordinate (K:=K) i-h i•coordinate j)=0
    rw [map_sub,map_smul,map_smul,row_coordinate,row_coordinate,
      weightedEval_apply,weightedEval_apply,ownI,ownJ,yi]
    simp only [smul_eq_mul]
    ring
  have vBoth := Submodule.mem_inf.mpr ⟨vZ,vAnn⟩
  change v∈ghostSpace (minimumInternalMaskWeights b)⊓
    annih (weightedBand (reflectedClock A) (minimumInternalH A b) 4) at vBoth
  rw [←actual_minimum_internal_raw_six_kernel strict ho F] at vBoth
  have loc (k : Fin 18) (off : nodes A k≠nodes A i) : v k=0 := by
    have ik : k≠i := fun e=>off (e ▸ rfl)
    have jk : k≠j := fun e=>off (e ▸ same.symm)
    simp [v,coordinate,Pi.single_apply,ik,jk,Ne.symm ik,Ne.symm jk]
  have vU : v∈U := Head.localized (Submodule.mem_inf.mp vBoth).1 (a:=nodes A i) loc
  have read : v i=h j := by simp [v,coordinate,Pi.single_apply,different,Ne.symm different]
  exact mul_ne_zero ih jh (by simpa only [read,h] using quiet v vU i)

#print axioms actual_minimum_quiet_raw_active_distinct

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
