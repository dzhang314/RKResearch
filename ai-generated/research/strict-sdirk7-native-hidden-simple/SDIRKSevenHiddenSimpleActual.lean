module
public import SDIRKSevenHiddenSimpleSound
public import SDIRKSevenHiddenActualClone
public import SDIRKSevenSimpleGhostActual

@[expose] public section
namespace RKResearch.Certified.Graded.SDIRKSeven.Border

open RKResearch RKResearch.Certified.MixedResidue.AAFour
open scoped Matrix

variable {K : Type} [Field K] [CharZero K]
variable {A : Matrix (Fin 8) (Fin 8) K} {b : Fin 8→K} {γ : K}

/-- Double physical cubic purity allows only rear A. Cubic-pure rows
may themselves be live or ghost. Neither a middle pivot nor any quartic
leading-coefficient guard is required. -/
theorem actual_double_cubic_pure_rear_A_of_replays (e : HiddenSimpleReplays)
    (ho : HasOrder 7 A b) (ha : A.IsLowerTriangular) (hd : ∀ i,A i i=γ) (hγ : γ≠0)
    (p₂ : CubicPureAt A 2) (p₃ : CubicPureAt A 3) :
    b 5≠0 ∧ RearArithmeticPhase γ A b := by
  let z := γ⁻¹
  let a := clock z A 3
  let u := frontFirstGap γ A
  let v := rearFirstGap γ A
  have af := (actual_hidden_third_arithmetic ho ha hd hγ p₂).1
  obtain ⟨cub,qua⟩ := actual_double_cubic_pure_contact ho ha hd hγ p₂ p₃
  have h5 : b 5≠0 := by
    intro g
    have r := actual_terminal_ghost_phase ho ha hd hγ g
    have m := actual_terminal_ghost_contacts ho ha hd hγ g true af.tapLive
    have q : causalQ z (arithmeticCoeffs u) (simpleRearCoeffs true v)=0 := by
      simpa only [A_causal_coeffs,simpleRearCoeffs,↓reduceIte] using m.nn
    have l : z*causalL z (arithmeticCoeffs u) (simpleRearCoeffs true v)=
        a*causalT z (arithmeticCoeffs u) (simpleRearCoeffs true v) := by
      simpa only [A_causal_coeffs,simpleRearCoeffs,↓reduceIte] using m.xn
    exact no_hidden_simple_contact e.ghostRear (by decide) cub qua r.cubic q l
  refine ⟨h5,(actual_rear_phase ho ha hd hγ h5).resolve_left ?_⟩
  intro r
  have raw : A 6 5=0 := by
    have h := r.tapZero
    unfold rearNearTap at h
    have g := (div_eq_zero_iff.mp h).resolve_right (mul_ne_zero hγ h5)
    exact (mul_eq_zero.mp g).resolve_right (terminal_chronology ho ha hd hγ).2.1
  have m := actual_scalar_cross_contacts ho ha hd hγ true false af.tapLive raw
  have q : causalQ z (arithmeticCoeffs u) (simpleRearCoeffs false (0:K))=0 := by
    simpa only [A_causal_coeffs,Z_causal_coeffs,zeroCausalCoeffs,simpleRearCoeffs,Bool.false_eq_true,↓reduceIte] using m.nn
  have l : z*causalL z (arithmeticCoeffs u) (simpleRearCoeffs false (0:K))=
      a*causalT z (arithmeticCoeffs u) (simpleRearCoeffs false (0:K)) := by
    simpa only [A_causal_coeffs,Z_causal_coeffs,zeroCausalCoeffs,simpleRearCoeffs,Bool.false_eq_true,↓reduceIte] using m.xn
  exact no_hidden_simple_contact e.zeroRear (by decide) cub qua rfl q l

theorem actual_clock_stable_rear_A_of_replays (e : HiddenSimpleReplays)
    (ho : HasOrder 7 A b) (ha : A.IsLowerTriangular) (hd : ∀ i,A i i=γ) (hγ : γ≠0)
    (st : CubicClockStable A) :
    b 5≠0 ∧ RearArithmeticPhase γ A b := by
  obtain ⟨p₂,p₃⟩ := actual_clock_stable_double_pure ho ha hd hγ st
  exact actual_double_cubic_pure_rear_A_of_replays e ho ha hd hγ p₂ p₃

#print axioms actual_double_cubic_pure_rear_A_of_replays
#print axioms actual_clock_stable_rear_A_of_replays
end RKResearch.Certified.Graded.SDIRKSeven.Border
end
