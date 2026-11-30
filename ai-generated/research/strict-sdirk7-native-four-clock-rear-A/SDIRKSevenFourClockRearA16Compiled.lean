module
public import SDIRKSevenFourClockRearA16Actual
public import SDIRKSevenFourClockRearA16Leaf

@[expose] public section
namespace RKResearch.Certified.Graded.SDIRKSeven.Border

open RKResearch RKResearch.Certified.Graded RKResearch.Certified.MixedResidue.AAFour
open scoped Matrix

variable {K : Type} [Field K] [CharZero K]
variable {A : Matrix (Fin 8) (Fin 8) K} {b : Fin 8→K} {γ : K}

theorem rearA16Replays_checked : RearA16Replays :=
  ⟨rearA16Norms_checked,rearA16Gap_checked,rearA16FrontZ_checked,
   rearA16FrontATails_checked,rearA16FrontA_checked⟩

theorem no_actual_four_live_rear_A
    (ho : HasOrder 7 A b) (ha : A.IsLowerTriangular) (hd : ∀ i,A i i=γ) (hγ : γ≠0)
    {T : Finset K} (cap : T.card≤4) (cover : ∀ i : Fin 8,b i≠0 → nodes A i∈T)
    (rg : RearTapGuard γ A b true) : False :=
  no_actual_four_live_rear_A_of_replays rearA16Replays_checked ho ha hd hγ cap cover rg

#print axioms no_actual_four_live_rear_A
end RKResearch.Certified.Graded.SDIRKSeven.Border
end
