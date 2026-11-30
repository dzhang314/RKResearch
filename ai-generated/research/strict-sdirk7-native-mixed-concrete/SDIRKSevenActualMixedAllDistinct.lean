module

public import SDIRKSevenConcreteMixedQuotient
public import SDIRKSevenConcreteAnchorSemantics
public import SDIRKSevenMixedSpacingContacts

@[expose] public section

/-! # Strict SDIRK7: actual nonexceptional, all-distinct mixed phase exclusion -/
namespace RKResearch.Certified.Graded.SDIRKSeven.Border

open RKResearch
open RKResearch.Certified.MixedResidue

variable {K : Type*} [Field K] [CharZero K]

/-- Conditional on the literal finite replay, this join has only the
ordinary kernel/Mathlib axioms. The real unknowns are never reduced. -/
theorem atomicMixedCertificate_of_literal_replay
    (receipt : allPassed=true) : AtomicMixedCertificate K := by
  intro z v hz hv
  subst v
  have e := literal_tape_nonzero receipt z hz
  rw [gateProgram_field] at e
  exact ⟨e.1,e.2.1,e.2.2⟩

variable {A : Matrix (Fin 8) (Fin 8) K} {b : Fin 8→K} {γ : K}

theorem no_actual_all_distinct_ZA_of_literal_replay
    (receipt : allPassed=true)
    (ho : HasOrder 7 A b) (ha : A.IsLowerTriangular) (hd : ∀ i,A i i=γ)
    (hγ : γ≠0) (vis : weightedSeed A b≠0) (hf : A 2 1=0) (hr : rearNearTap γ A b≠0)
    (h1 : rearFirstGap γ A≠1) (h2 : rearFirstGap γ A≠2)
    (distinct : Function.Injective (literalModelClock false γ⁻¹ A)) : False :=
  no_actual_ZA_of_anchor_certificate (atomicMixedCertificate_of_literal_replay receipt) ho ha hd hγ vis hf hr h1 h2 distinct

theorem no_actual_all_distinct_AZ_of_literal_replay
    (receipt : allPassed=true)
    (ho : HasOrder 7 A b) (ha : A.IsLowerTriangular) (hd : ∀ i,A i i=γ)
    (hγ : γ≠0) (vis : weightedSeed A b≠0) (hf : frontNearTap γ A≠0) (hr : A 6 5=0)
    (h1 : frontFirstGap γ A≠1) (h2 : frontFirstGap γ A≠2)
    (distinct : Function.Injective (literalModelClock true γ⁻¹ A)) : False :=
  no_actual_AZ_of_anchor_certificate (atomicMixedCertificate_of_literal_replay receipt) ho ha hd hγ vis hf hr h1 h2 distinct

/-- No stride exclusions are needed when all eight original clocks are distinct:
the two exceptional strides each force a particular physical alias. -/
theorem no_actual_distinct_ZA_of_literal_replay
    (receipt : allPassed=true)
    (ho : HasOrder 7 A b) (ha : A.IsLowerTriangular) (hd : ∀ i,A i i=γ)
    (hγ : γ≠0) (vis : weightedSeed A b≠0) (hf : A 2 1=0) (hr : rearNearTap γ A b≠0)
    (distinct : Function.Injective (literalModelClock false γ⁻¹ A)) : False := by
  have g7 := (terminal_seed_formula ho ha hd hγ).1 vis
  have b5 := actual_rear_weight_live_of_seed ho ha hd hγ g7
  by_cases h1 : rearFirstGap γ A=1
  · have e := (actual_ZA_spacing_one_alias ho ha hd hγ hf b5 hr h1).2
    have h : literalModelClock false γ⁻¹ A 4=literalModelClock false γ⁻¹ A 6 := by
      simpa only [literalModelClock_front] using e
    exact (by decide : (4:Fin 8)≠6) (distinct h)
  by_cases h2 : rearFirstGap γ A=2
  · have e := (actual_ZA_spacing_two_alias ho ha hd hγ hf b5 hr h2).2
    have h : literalModelClock false γ⁻¹ A 4=literalModelClock false γ⁻¹ A 7 := by
      simpa only [literalModelClock_front] using e
    exact (by decide : (4:Fin 8)≠7) (distinct h)
  exact no_actual_all_distinct_ZA_of_literal_replay receipt ho ha hd hγ vis hf hr h1 h2 distinct

theorem no_actual_distinct_AZ_of_literal_replay
    (receipt : allPassed=true)
    (ho : HasOrder 7 A b) (ha : A.IsLowerTriangular) (hd : ∀ i,A i i=γ)
    (hγ : γ≠0) (vis : weightedSeed A b≠0) (hf : frontNearTap γ A≠0) (hr : A 6 5=0)
    (distinct : Function.Injective (literalModelClock true γ⁻¹ A)) : False := by
  by_cases h1 : frontFirstGap γ A=1
  · have e := (actual_AZ_spacing_one_alias ho ha hd hγ hf hr h1).2
    have h : literalModelClock true γ⁻¹ A 3=literalModelClock true γ⁻¹ A 1 := by
      rw [literalModelClock_rear,literalModelClock_rear,e]
    exact (by decide : (3:Fin 8)≠1) (distinct h)
  by_cases h2 : frontFirstGap γ A=2
  · have e := (actual_AZ_spacing_two_alias ho ha hd hγ hf hr h2).2
    have h : literalModelClock true γ⁻¹ A 3=literalModelClock true γ⁻¹ A 0 := by
      rw [literalModelClock_rear,literalModelClock_rear,e]
    exact (by decide : (3:Fin 8)≠0) (distinct h)
  exact no_actual_all_distinct_AZ_of_literal_replay receipt ho ha hd hγ vis hf hr h1 h2 distinct

#print axioms atomicMixedCertificate_of_literal_replay
#print axioms no_actual_distinct_ZA_of_literal_replay
#print axioms no_actual_distinct_AZ_of_literal_replay

end RKResearch.Certified.Graded.SDIRKSeven.Border
end
