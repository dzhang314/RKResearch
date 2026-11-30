module
public import SDIRKSevenFourClockPureAGSound
public import SDIRKSevenFourClockPureAGLeaf
public import SDIRKSevenFourClockGZLeaf

@[expose] public section
namespace RKResearch.Certified.Graded.SDIRKSeven.Border

open RKResearch RKResearch.Certified.Graded RKResearch.Certified.MixedResidue.AAFour
open scoped Matrix

variable {K : Type} [Field K] [CharZero K]
variable {A : Matrix (Fin 8) (Fin 8) K} {b : Fin 8→K} {γ : K}

theorem actual_hidden_four_live_G_mask
    (ho : HasOrder 7 A b) (ha : A.IsLowerTriangular) (hd : ∀ i,A i i=γ) (hγ : γ≠0)
    {T : Finset K} (cap : T.card≤4) (cover : ∀ i : Fin 8,b i≠0 → nodes A i∈T)
    (hidden : zeroSpace A 3≤ghostSpace b) (b5 : b 5=0) :
    ghostSet b=({0,1,2,5}:Finset (Fin 8)) ∧ FrontArithmeticPhase γ A :=
  actual_hidden_four_live_G_mask_of_replays fourClockGZChecked pureAGChecked ho ha hd hγ cap cover hidden b5

#print axioms actual_hidden_four_live_G_mask
end RKResearch.Certified.Graded.SDIRKSeven.Border
end
