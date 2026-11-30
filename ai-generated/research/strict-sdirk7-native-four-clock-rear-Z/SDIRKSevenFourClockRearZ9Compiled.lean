module
public import SDIRKSevenFourClockRearZ9Actual
public import SDIRKSevenFourClockRearZ9Leaf

@[expose] public section
namespace RKResearch.Certified.Graded.SDIRKSeven.Border

open RKResearch RKResearch.Certified.Graded RKResearch.Certified.MixedResidue.AAFour
open scoped Matrix

variable {K : Type} [Field K] [CharZero K]
variable {A : Matrix (Fin 8) (Fin 8) K} {b : Fin 8→K} {γ : K}

theorem rearZ9Replays_checked : RearZ9Replays :=
  ⟨rearZ9Tail_checked,rearZ9Norm_checked,rearZ9Unit_checked⟩

theorem no_actual_four_live_rear_Z
    (ho : HasOrder 7 A b) (ha : A.IsLowerTriangular) (hd : ∀ i,A i i=γ) (hγ : γ≠0)
    {T : Finset K} (cap : T.card≤4) (cover : ∀ i : Fin 8,b i≠0 → nodes A i∈T)
    (b5 : b 5≠0) (rear : RearZeroPhase γ A b) : False :=
  no_actual_four_live_rear_Z_of_replays rearZ9Replays_checked ho ha hd hγ cap cover b5 rear

#print axioms no_actual_four_live_rear_Z
end RKResearch.Certified.Graded.SDIRKSeven.Border
end
