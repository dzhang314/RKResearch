module
public import SDIRKSevenHiddenNormResidue
public import SDIRKSevenHiddenFiveClockJoin

@[expose] public section
namespace RKResearch.Certified.Graded.SDIRKSeven.Border

open RKResearch RKResearch.Certified.MixedResidue.AAFour
open scoped Matrix

variable {K : Type} [Field K] [CharZero K]
variable {A : Matrix (Fin 8) (Fin 8) K} {b : Fin 8→K} {γ : K}

/-- Every original width-eight strict tableau with two consecutive
physically cubic-pure rows at positions two and three (0-based) is
excluded. No premise about the zero weights at those or other rows. -/
theorem no_actual_double_cubic_pure_of_replays
    (hZG : HiddenSimpleReplays) (r : HiddenASpectralWitness) (hAA : hiddenASpectralPassed r=true)
    (ho : HasOrder 7 A b) (ha : A.IsLowerTriangular) (hd : ∀ i,A i i=γ) (hγ : γ≠0)
    (p₂ : CubicPureAt A 2) (p₃ : CubicPureAt A 3) : False := by
  have a := (actual_hidden_third_arithmetic ho ha hd hγ p₂).1
  obtain ⟨b5,v⟩ := actual_double_cubic_pure_rear_A_of_replays hZG ho ha hd hγ p₂ p₃
  obtain ⟨h,q⟩ := actual_double_cubic_pure_contact ho ha hd hγ p₂ p₃
  have p := actual_scalar_cross_contacts ho ha hd hγ true true a.tapLive ⟨b5,v.tapLive⟩
  rw [A_causal_coeffs,A_causal_coeffs] at p
  exact no_hidden_AA_spectral_contact r hAA h q (inv_ne_zero hγ) p

theorem no_actual_two_ghost_hidden_of_replays
    (hZG : HiddenSimpleReplays) (r : HiddenASpectralWitness) (hAA : hiddenASpectralPassed r=true)
    (ho : HasOrder 7 A b) (ha : A.IsLowerTriangular) (hd : ∀ i,A i i=γ) (hγ : γ≠0)
    (ghost : (ghostSet b).card=2) (hidden : zeroSpace A 3≤ghostSpace b) : False := by
  obtain ⟨p₂,p₃⟩ := actual_two_ghost_hidden_double_pure ho ha hd hγ ghost hidden
  exact no_actual_double_cubic_pure_of_replays hZG r hAA ho ha hd hγ p₂ p₃

theorem no_actual_five_clock_hidden_of_replays
    (hZG : HiddenSimpleReplays) (r : HiddenASpectralWitness) (hAA : hiddenASpectralPassed r=true)
    (ho : HasOrder 7 A b) (ha : A.IsLowerTriangular) (hd : ∀ i,A i i=γ) (hγ : γ≠0)
    {T : Finset K} (five : 5≤T.card)
    (cover : ∀ x∈T,∃ i : Fin 8,b i≠0 ∧ nodes A i=x)
    (hidden : zeroSpace A 3≤ghostSpace b) : False := by
  obtain ⟨p₂,p₃⟩ := actual_five_clock_hidden_double_pure ho ha hd hγ five cover hidden
  exact no_actual_double_cubic_pure_of_replays hZG r hAA ho ha hd hγ p₂ p₃

#print axioms no_actual_double_cubic_pure_of_replays
#print axioms no_actual_two_ghost_hidden_of_replays
#print axioms no_actual_five_clock_hidden_of_replays
end RKResearch.Certified.Graded.SDIRKSeven.Border
end
