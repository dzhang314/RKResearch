module
public import ERK12WidthEighteenGhostAnnihilatorMask
public import ERK12WidthEighteenMinimumDelayedVisibleKernel

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Module RKCert.Endpoint.WeightedClock
open scoped Matrix
noncomputable section

variable {K : Type*} [Field K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18 → K}

/-- Only for masking: both the original tableau and original b are
unchanged. Original physical origin is disallowed as an internal ghost. -/
def minimumInternalMaskWeights (b : Fin 18→K) : Fin 18→K := by
  classical
  exact fun i=>if i=0 then 1 else b i

abbrev minimumInternalH (A : Matrix (Fin 18) (Fin 18) K) (b : Fin 18→K) : Fin 18→K :=
  ghostRestrictRow (minimumInternalMaskWeights b) (quadraticSeed A b)

theorem minimum_internal_raw_mask_zero_sites :
    physicalZeroSites (minimumInternalMaskWeights b)=(physicalZeroSites b).erase 0 := by
  classical
  ext i
  by_cases origin : i=0
  · simp [minimumInternalMaskWeights,Finset.mem_erase,origin]
  · simp [minimumInternalMaskWeights,Finset.mem_erase,origin]

theorem actual_anchored_raw_six_eq_internal_mask
    (strict : ∀ i k,i≤k → A i k=0) (ho : HasOrder 12 A b) :
    (zeroSpace A 6⊓ghostSpace b : Submodule K (Fin 18→K))=
      ghostSpace (minimumInternalMaskWeights b)⊓treeSpace A 6 := by
  classical
  let a := minimumInternalMaskWeights b
  ext v
  simp only [Submodule.mem_inf]
  constructor
  · rintro ⟨pure,raw⟩
    refine ⟨mem_ghostSpace.mpr (fun i=>?_ ),zeroSpace_le_treeSpace A 6 pure⟩
    by_cases origin : i=0
    · subst i
      have z : v 0=0 := origin_zeroSpace strict 6 pure
      rw [z,mul_zero]
    · simpa only [a,minimumInternalMaskWeights,ite_eq_right origin] using mem_ghostSpace.mp raw i
  · rintro ⟨masked,through⟩
    have origin : v 0=0 := by
      have coeff : minimumInternalMaskWeights b 0=1 := by simp [minimumInternalMaskWeights]
      have q := mem_ghostSpace.mp masked (0:Fin 18)
      rwa [coeff,one_mul] at q
    have raw : v∈ghostSpace b := mem_ghostSpace.mpr (fun i=>by
      by_cases atZero : i=0
      · rw [atZero,origin,mul_zero]
      · simpa only [minimumInternalMaskWeights,ite_eq_right atZero] using mem_ghostSpace.mp masked i)
    exact ⟨actual_raw_anchored_E6_is_pure strict ho raw origin through,raw⟩

theorem minimum_internal_ghost_mask_kills_output (v : Fin 18→K) :
    diag (ghostIndicator (minimumInternalMaskWeights b)) (diag b v)=0 := by
  classical
  rw [ghostIndicator_row]
  funext i
  by_cases origin : i=0
  · simp [ghostRestrictRow,minimumInternalMaskWeights,origin]
  · by_cases raw : b i=0 <;> simp [ghostRestrictRow,minimumInternalMaskWeights,origin,raw,diag_apply]

/-- The single genuine weighted unit line disappears under the
actual internal raw mask, leaving exactly the four h marks. -/
theorem actual_minimum_delayed_internal_annihilator_mask {t : Fin 18}
    (F : MinimumDelayedVisibleGrowth A b t) :
    (annih (treeSpace A 6)).map (diag (ghostIndicator (minimumInternalMaskWeights b)))=
      weightedBand (reflectedClock A) (minimumInternalH A b) 4 := by
  let B := (zeroSpace A 5).map (diag b)
  let G := diag (ghostIndicator (minimumInternalMaskWeights b))
  have zero : B.map G=⊥ := by
    apply bot_unique
    rintro _ ⟨_,⟨v,_,rfl⟩,rfl⟩
    exact (Submodule.mem_bot K).mpr (minimum_internal_ghost_mask_kills_output v)
  rw [F.annihSplit,Submodule.map_sup,masked_weightedBand_eq]
  change _⊔B.map G=_
  rw [zero,sup_bot_eq]

theorem actual_minimum_internal_raw_six_kernel
    (strict : ∀ i k,i≤k → A i k=0) (ho : HasOrder 12 A b)
    {t : Fin 18} (F : MinimumDelayedVisibleGrowth A b t) :
    (zeroSpace A 6⊓ghostSpace b : Submodule K (Fin 18→K))=
      ghostSpace (minimumInternalMaskWeights b)⊓
        annih (weightedBand (reflectedClock A) (minimumInternalH A b) 4) := by
  rw [actual_anchored_raw_six_eq_internal_mask strict ho,ghost_inf_eq_masked_annihilator,
    actual_minimum_delayed_internal_annihilator_mask F]

#print axioms actual_anchored_raw_six_eq_internal_mask
#print axioms actual_minimum_delayed_internal_annihilator_mask
#print axioms actual_minimum_internal_raw_six_kernel

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
