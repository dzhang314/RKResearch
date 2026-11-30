module
public import SDIRKSevenHiddenSimpleActual
public import RKCert.Research.SDIRKSevenEightStageGhostExclusion

@[expose] public section
namespace RKResearch.Certified.Graded.SDIRKSeven.Border

open RKResearch RKResearch.Certified.MixedResidue.AAFour
open scoped Matrix

variable {K : Type} [Field K] [CharZero K]
variable {A : Matrix (Fin 8) (Fin 8) K} {b : Fin 8→K} {γ : K}

/-- Reuse the previously reviewed five-live-clock stability theorem;
only its structure, not its rational coefficient conclusion. -/
theorem actual_two_ghost_hidden_double_pure (ho : HasOrder 7 A b) (ha : A.IsLowerTriangular)
    (hd : ∀ i,A i i=γ) (hγ : γ≠0) (ghost : (ghostSet b).card=2)
    (hidden : zeroSpace A 3≤ghostSpace b) :
    CubicPureAt A 2 ∧ CubicPureAt A 3 :=
  actual_clock_stable_double_pure ho ha hd hγ
    (actual_two_ghost_hidden_clock_stable ho ha (fun i=>hd i ▸ hγ) ghost hidden)

theorem actual_five_clock_hidden_double_pure (ho : HasOrder 7 A b) (ha : A.IsLowerTriangular)
    (hd : ∀ i,A i i=γ) (hγ : γ≠0)
    {T : Finset K} (five : 5≤T.card)
    (cover : ∀ x∈T,∃ i : Fin 8,b i≠0 ∧ nodes A i=x)
    (hidden : zeroSpace A 3≤ghostSpace b) :
    CubicPureAt A 2 ∧ CubicPureAt A 3 :=
  actual_clock_stable_double_pure ho ha hd hγ
    (fun _ hp=>SDIRKSeven.cubic_clock_invariant_of_hidden ho ha (fun i=>hd i ▸ hγ) five cover hidden hp)

#print axioms actual_five_clock_hidden_double_pure
end RKResearch.Certified.Graded.SDIRKSeven.Border
end
