module
public import SDIRKSevenFourClockRearZ9Sound
public import SDIRKSevenSimpleGhostActual

@[expose] public section
namespace RKResearch.Certified.Graded.SDIRKSeven.Border

open RKResearch RKResearch.Certified.Graded RKResearch.Certified.MixedResidue.AAFour
open scoped Matrix

variable {K : Type} [Field K] [CharZero K]
variable {A : Matrix (Fin 8) (Fin 8) K} {b : Fin 8→K} {γ : K}

/-- At most four live labels and an actual live rear Z are impossible
for both fronts. The crossing model is exactly independent of rear v. -/
theorem no_actual_four_live_rear_Z_of_replays (r : RearZ9Replays)
    (ho : HasOrder 7 A b) (ha : A.IsLowerTriangular) (hd : ∀ i,A i i=γ) (hγ : γ≠0)
    {T : Finset K} (cap : T.card≤4) (cover : ∀ i : Fin 8,b i≠0 → nodes A i∈T)
    (b5 : b 5≠0) (rear : RearZeroPhase γ A b) : False := by
  have raw := actual_rear_Z_raw_tap ho ha hd hγ b5 rear
  by_cases f : A 2 1=0
  · exact no_actual_ZZ ho ha hd hγ f raw
  · have fg : FrontTapGuard γ A true := div_ne_zero f hγ
    have h := actual_four_clock_rear_Z_projection ho ha hd hγ cap cover b5 rear
    have w := actual_causal_QP ho ha hd hγ true false fg raw
    rw [A_causal_coeffs,Z_causal_coeffs] at w
    exact no_rearZ9_front_A r h w.1 w.2

#print axioms no_actual_four_live_rear_Z_of_replays
end RKResearch.Certified.Graded.SDIRKSeven.Border
end
