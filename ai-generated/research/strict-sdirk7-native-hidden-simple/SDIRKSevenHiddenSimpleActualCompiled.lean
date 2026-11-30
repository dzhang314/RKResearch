module
public import SDIRKSevenHiddenSimpleActual
public import SDIRKSevenHiddenSimpleLeaf

@[expose] public section
namespace RKResearch.Certified.Graded.SDIRKSeven.Border

open RKResearch RKResearch.Certified.MixedResidue.AAFour
open scoped Matrix

variable {K : Type} [Field K] [CharZero K]
variable {A : Matrix (Fin 8) (Fin 8) K} {b : Fin 8→K} {γ : K}

theorem actual_double_cubic_pure_rear_A
    (ho : HasOrder 7 A b) (ha : A.IsLowerTriangular) (hd : ∀ i,A i i=γ) (hγ : γ≠0)
    (p₂ : CubicPureAt A 2) (p₃ : CubicPureAt A 3) :
    b 5≠0 ∧ RearArithmeticPhase γ A b :=
  actual_double_cubic_pure_rear_A_of_replays ⟨hiddenSimpleCheckedZ,hiddenSimpleCheckedG⟩
    ho ha hd hγ p₂ p₃

#print axioms actual_double_cubic_pure_rear_A
end RKResearch.Certified.Graded.SDIRKSeven.Border
end
