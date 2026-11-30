module
public import SDIRKSevenFourClockFinalGActual
public import SDIRKSevenFourClockFinalGLeaf
public import SDIRKSevenFourClockGZLeaf

@[expose] public section
namespace RKResearch.Certified.Graded.SDIRKSeven.Border

open RKResearch RKResearch.Certified.Graded RKResearch.Certified.MixedResidue.AAFour
open scoped Matrix

variable {K : Type} [Field K] [CharZero K]
variable {A : Matrix (Fin 8) (Fin 8) K} {b : Fin 8→K} {γ : K}

theorem no_actual_four_live_final_G
    (ho : HasOrder 7 A b) (ha : A.IsLowerTriangular) (hd : ∀ i,A i i=γ) (hγ : γ≠0)
    {T : Finset K} (cap : T.card≤4) (cover : ∀ i : Fin 8,b i≠0 → nodes A i∈T)
    (b5 : b 5=0) : False :=
  no_actual_four_live_final_G_of_replays fourClockGZChecked fourGTail_checked fourGNorm_checked
    fourGUnit_checked ho ha hd hγ cap cover b5

#print axioms no_actual_four_live_final_G
end RKResearch.Certified.Graded.SDIRKSeven.Border
end
