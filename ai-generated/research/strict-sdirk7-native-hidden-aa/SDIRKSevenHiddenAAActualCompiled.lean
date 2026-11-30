module
public import SDIRKSevenHiddenAAActual
public import SDIRKSevenHiddenSimpleLeaf
public import SDIRKSevenHiddenSpectralLeaf

@[expose] public section
namespace RKResearch.Certified.Graded.SDIRKSeven.Border

open RKResearch RKResearch.Certified.MixedResidue.AAFour
open scoped Matrix

variable {K : Type} [Field K] [CharZero K]
variable {A : Matrix (Fin 8) (Fin 8) K} {b : Fin 8→K} {γ : K}

theorem no_actual_double_cubic_pure
    (ho : HasOrder 7 A b) (ha : A.IsLowerTriangular) (hd : ∀ i,A i i=γ) (hγ : γ≠0)
    (p₂ : CubicPureAt A 2) (p₃ : CubicPureAt A 3) : False :=
  no_actual_double_cubic_pure_of_replays ⟨hiddenSimpleCheckedZ,hiddenSimpleCheckedG⟩
    exactHiddenASpectral hiddenASpectralChecked ho ha hd hγ p₂ p₃

#print axioms no_actual_double_cubic_pure
end RKResearch.Certified.Graded.SDIRKSeven.Border
end
