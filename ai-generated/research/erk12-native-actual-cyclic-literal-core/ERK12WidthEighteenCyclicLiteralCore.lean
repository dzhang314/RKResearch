module

public import ERK12WidthEighteenCyclicFibres
public import ERK12WidthEighteenMinimumLiveHead
public import ERK12WidthEighteenRawHKernel
public import ERKNativeGhostRelativeRank

@[expose] public section

/-! # Exact physical nonorigin core of the genuine cyclic quintic -/
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen
open RKResearch Reverse Module
open scoped Matrix

noncomputable section
variable {K : Type*} [Field K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

/-- Zero entries mark exactly the physical nonorigin stages for
which both original output and first residual vanish. -/
def cyclicInternalNullWeights (A : Matrix (Fin 18) (Fin 18) K) (b : Fin 18→K) :
    Fin 18→K := by
  classical
  exact fun i=>if i≠0 ∧ b i=0 ∧ firstSeed A b i=0 then 0 else 1

@[simp] theorem cyclic_internal_null_weights_zero (i : Fin 18) :
    cyclicInternalNullWeights A b i=0 ↔ i≠0 ∧ b i=0 ∧ firstSeed A b i=0 := by
  classical
  by_cases h : i≠0 ∧ b i=0 ∧ firstSeed A b i=0 <;> simp [cyclicInternalNullWeights,h]

private theorem physical_axes_expansion (v : Fin 18→K) :
    (∑ i : Fin 18,v i • coordinate i)=v := by
  classical
  funext j
  rw [Finset.sum_apply,Finset.sum_eq_single j]
  · simp [coordinate]
  · intro i _ off
    simp [coordinate,off.symm]
  · simp

variable [CharZero K]

/-- A simultaneously raw and first-residual-null physical site
other than the strict origin contributes its literal coordinate
axis to the true invariant quintic core. -/
theorem actual_minimum_cyclic_internal_null_axis
    (strict : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6=6) (nonaligned : firstSeed A b≠0)
    (noEigen : ∀ a : K,diag (reflectedClock A) (firstSeed A b)≠a • firstSeed A b)
    (escape : ¬(back A b 1).map (diag (reflectedClock A))≤back A b 1)
    {r : ℕ} {U : Submodule K (Fin 18→K)} {w : Fin 18→K}
    (H : MinimumLiveHead A r U w) {i : Fin 18}
    (origin : i≠0) (raw : b i=0) (quiet : firstSeed A b i=0) :
    coordinate (K:=K) i∈U := by
  classical
  have numer := actual_minimum_cyclic_seed_null_axis strict ho f6 nonaligned noEigen escape quiet
  have six := actual_raw_anchored_E6_is_pure strict ho (axis_in_ghostSpace raw)
    (by simp [coordinate,origin.symm]) numer
  apply H.localized six (a:=nodes A i)
  intro j off
  have ne : j≠i := fun e=>off (congrArg (nodes A) e)
  simp [coordinate,ne]

/-- The entire invariant quintic core is a coordinate kernel on
precisely the original nonorigin simultaneous-null sites. In
particular its rank counts physical sites, not pooled clocks. -/
theorem actual_minimum_cyclic_literal_core
    (strict : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6=6) (nonaligned : firstSeed A b≠0)
    (noEigen : ∀ a : K,diag (reflectedClock A) (firstSeed A b)≠a • firstSeed A b)
    (escape : ¬(back A b 1).map (diag (reflectedClock A))≤back A b 1)
    {r : ℕ} {U : Submodule K (Fin 18→K)} {w : Fin 18→K}
    (H : MinimumLiveHead A r U w) :
    U=ghostSpace (cyclicInternalNullWeights A b) ∧
      finrank K U=(physicalZeroSites (cyclicInternalNullWeights A b)).card := by
  classical
  let a := cyclicInternalNullWeights A b
  have room : U=ghostSpace a := by
    apply le_antisymm
    · intro v hv
      apply mem_ghostSpace.mpr
      intro i
      by_cases z : a i=0
      · rw [z,zero_mul]
      · have vz : v i=0 := by
          by_cases origin : i=0
          · subst i
            exact origin_zeroSpace strict 5 (H.inside hv)
          · by_contra nz
            have g (active : b i≠0 ∨ firstSeed A b i≠0) : False :=
              nz (actual_minimum_cyclic_core_silent strict ho f6 nonaligned noEigen escape
                H.stable H.inside hv i active)
            have raw : b i=0 := by by_contra e; exact g (Or.inl e)
            have quiet : firstSeed A b i=0 := by by_contra e; exact g (Or.inr e)
            exact z ((cyclic_internal_null_weights_zero i).mpr ⟨origin,raw,quiet⟩)
        rw [vz,mul_zero]
    · intro v hv
      rw [←physical_axes_expansion v]
      apply U.sum_mem
      intro i _
      by_cases z : a i=0
      · obtain ⟨origin,raw,quiet⟩ := (cyclic_internal_null_weights_zero i).mp z
        exact U.smul_mem _ (actual_minimum_cyclic_internal_null_axis strict ho f6
          nonaligned noEigen escape H origin raw quiet)
      · have vz := (mul_eq_zero.mp (mem_ghostSpace.mp hv i)).resolve_left z
        rw [vz,zero_smul]
        exact U.zero_mem
  exact ⟨room,room.symm ▸ finrank_ghostSpace_eq_card a⟩

#print axioms cyclic_internal_null_weights_zero
#print axioms actual_minimum_cyclic_internal_null_axis
#print axioms actual_minimum_cyclic_literal_core

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
