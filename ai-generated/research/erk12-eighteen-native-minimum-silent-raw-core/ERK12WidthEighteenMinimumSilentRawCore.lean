module
public import ERK12WidthEighteenMinimumCoreScoreSilence
public import ERK12WidthEighteenMinimumInternalRawKernel

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Module Polynomial RKCert.Endpoint RKCert.Endpoint.WeightedClock
open scoped Matrix Classical
noncomputable section

variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18 → K}

def minimumSilentRawSites (A : Matrix (Fin 18) (Fin 18) K) (b : Fin 18→K) : Finset (Fin 18) :=
  Finset.univ.filter (fun i=>i≠0 ∧ b i=0 ∧ quadraticSeed A b i=0)

theorem mem_minimumSilentRawSites (i : Fin 18) :
    i∈minimumSilentRawSites A b ↔ i≠0 ∧ b i=0 ∧ quadraticSeed A b i=0 := by
  simp [minimumSilentRawSites]

/-- Every internal h-silent raw coordinate lies in the original
core, together with its whole literal coordinate span. This
never assigns a pure coordinate to the physical origin. -/
theorem actual_minimum_silent_raw_space_in_core
    (strict : ∀ i k,i≤k → A i k=0) (ho : HasOrder 12 A b)
    {t : Fin 18} (F : MinimumDelayedVisibleGrowth A b t)
    {r : ℕ} {U : Submodule K (Fin 18→K)} {w : Fin 18→K} (Head : MinimumLiveHead A r U w) :
    scoreSpace K (minimumSilentRawSites A b)≤U := by
  intro v hv
  let S := minimumSilentRawSites A b
  have outside (i : Fin 18) (no : i∉S) : v i=0 := mem_score_space.mp hv i no
  have raw : v∈ghostSpace (minimumInternalMaskWeights b) := by
    apply mem_ghostSpace.mpr
    intro i
    by_cases yes : i∈S
    · obtain ⟨i0,bi,_⟩ := (mem_minimumSilentRawSites i).mp yes
      simp only [minimumInternalMaskWeights,ite_eq_right i0,bi,zero_mul]
    · rw [outside i yes,mul_zero]
  have quiet (i : Fin 18) : quadraticSeed A b i*v i=0 := by
    by_cases yes : i∈S
    · rw [((mem_minimumSilentRawSites i).mp yes).2.2,zero_mul]
    · rw [outside i yes,mul_zero]
  have dual : v∈annih (weightedBand (reflectedClock A) (minimumInternalH A b) 4) := by
    apply mem_annih.mpr
    intro u hu
    obtain ⟨P,_,rfl⟩ := mem_weightedBand.mp hu
    simp only [row_apply,dotProduct,weightedEval_apply]
    apply Finset.sum_eq_zero
    intro i _
    by_cases yes : i∈S
    · have h := ((mem_minimumSilentRawSites i).mp yes).2.2
      simp [minimumInternalH,ghostRestrictRow,h]
    · rw [outside i yes,zero_mul]
  have pureRaw := Submodule.mem_inf.mpr ⟨raw,dual⟩
  rw [←actual_minimum_internal_raw_six_kernel strict ho F] at pureRaw
  exact actual_minimum_silent_sextic_in_core strict ho F Head (Submodule.mem_inf.mp pureRaw).1 quiet

/-- For h-silent U, the raw core is precisely the coordinate mask,
including the exact rank count of silent internal raw rows. -/
theorem actual_minimum_silent_raw_core_exact
    (strict : ∀ i k,i≤k → A i k=0) (ho : HasOrder 12 A b)
    {t : Fin 18} (F : MinimumDelayedVisibleGrowth A b t)
    {r : ℕ} {U : Submodule K (Fin 18→K)} {w : Fin 18→K} (Head : MinimumLiveHead A r U w)
    (quiet : ∀ v∈U,∀ i,quadraticSeed A b i*v i=0) :
    U⊓ghostSpace b=scoreSpace K (minimumSilentRawSites A b) := by
  apply le_antisymm
  · intro v hv
    obtain ⟨paid,raw⟩ := Submodule.mem_inf.mp hv
    have z := origin_zeroSpace strict 5 (Head.inside paid)
    apply mem_score_space.mpr
    intro i no
    by_contra vi
    have i0 : i≠0 := fun e=>vi (e.symm ▸ z)
    have bi := (mul_eq_zero.mp (mem_ghostSpace.mp raw i)).resolve_right vi
    have hi := (mul_eq_zero.mp (quiet v paid i)).resolve_right vi
    exact no ((mem_minimumSilentRawSites i).mpr ⟨i0,bi,hi⟩)
  · intro v hv
    refine Submodule.mem_inf.mpr ⟨actual_minimum_silent_raw_space_in_core strict ho F Head hv,?_⟩
    apply mem_ghostSpace.mpr
    intro i
    by_cases yes : i∈minimumSilentRawSites A b
    · rw [((mem_minimumSilentRawSites i).mp yes).2.1,zero_mul]
    · rw [mem_score_space.mp hv i yes,mul_zero]

#print axioms actual_minimum_silent_raw_space_in_core
#print axioms actual_minimum_silent_raw_core_exact

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
