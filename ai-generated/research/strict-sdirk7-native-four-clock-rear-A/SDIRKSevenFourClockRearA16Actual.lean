module
public import SDIRKSevenFourClockRearA16Sound

@[expose] public section
namespace RKResearch.Certified.Graded.SDIRKSeven.Border

open RKResearch RKResearch.Certified.Graded RKResearch.Certified.MixedResidue.AAFour
open scoped Matrix

variable {K : Type} [Field K] [CharZero K]
variable {A : Matrix (Fin 8) (Fin 8) K} {b : Fin 8→K} {γ : K}

/-- The obstructions both use the actual affine rear read. No
nonzero quotient leader or real-root selection is assumed. -/
theorem no_actual_four_live_rear_A_of_replays (e : RearA16Replays)
    (ho : HasOrder 7 A b) (ha : A.IsLowerTriangular) (hd : ∀ i,A i i=γ) (hγ : γ≠0)
    {T : Finset K} (cap : T.card≤4) (cover : ∀ i : Fin 8,b i≠0 → nodes A i∈T)
    (rg : RearTapGuard γ A b true) : False := by
  obtain ⟨f,lin⟩ := actual_four_clock_rear_A_projection ho ha hd hγ cap cover rg
  by_cases a : A 2 1=0
  · have fg : FrontTapGuard γ A false := a
    have q := actual_causal_QP ho ha hd hγ false true fg rg
    rw [A_causal_coeffs] at q
    exact no_rear_A16_front_Z e f lin q.1
  · have fg : FrontTapGuard γ A true := div_ne_zero a hγ
    have q := actual_causal_QP ho ha hd hγ true true fg rg
    rw [show causalPhaseCoeffs (rearFirstGap γ A) true=arithmeticCoeffs (rearFirstGap γ A)
      from A_causal_coeffs _] at q
    exact no_rear_A16_front_A e f lin q.1 q.2

theorem actual_four_clock_rear_A_affine_leader_of_replay (e : RearA16Replays)
    (ho : HasOrder 7 A b) (ha : A.IsLowerTriangular) (hd : ∀ i,A i i=γ) (hγ : γ≠0)
    {T : Finset K} (cap : T.card≤4) (cover : ∀ i : Fin 8,b i≠0 → nodes A i∈T)
    (rg : RearTapGuard γ A b true) : fourRearARead1 γ⁻¹≠0 :=
  rearA16_actual_affine_leader
    (actual_four_clock_rear_A_projection ho ha hd hγ cap cover rg).1 e.norms.1 e.gap

#print axioms no_actual_four_live_rear_A_of_replays
#print axioms actual_four_clock_rear_A_affine_leader_of_replay
end RKResearch.Certified.Graded.SDIRKSeven.Border
end
