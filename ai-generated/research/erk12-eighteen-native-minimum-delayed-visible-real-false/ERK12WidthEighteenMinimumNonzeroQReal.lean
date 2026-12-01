module
public import ERK12WidthEighteenMinimumZeroFreeReal
public import ERK12WidthEighteenMinimumOneUnbegunFalse
public import ERK12WidthEighteenMinimumTwoUnbegunFalse

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Polynomial RKCert.Endpoint CardinalPair
open scoped Matrix Classical
noncomputable section

variable {A : Matrix (Fin 18) (Fin 18) ℝ} {b : Fin 18→ℝ}

/-- Original-order real minimum aligned/delayed/growing-visible
three-unit masks cannot carry any nonzero delayed numerator.
The actual roots of D shared by Q, including none or repeated
Q factors, are all included. -/
theorem actual_real_minimum_nonzero_numerator_false
    (strict : ∀ i j,i≤j→A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=6)
    {t : Fin 18} (last : LastActive b t) (D : MinimumAlignedDelayed A b t)
    (F : MinimumDelayedVisibleGrowth A b t) (prot : MinimumProtectedAligned A b t)
    {U : Submodule ℝ (Fin 18→ℝ)} {w : Fin 18→ℝ} (Head : MinimumLiveHead A 2 U w)
    (inside : U≤zeroSpace A 4) (w4 : w∈zeroSpace A 4)
    (quiet : ∀ u∈U,∀ k,quadraticSeed A b k*u k=0)
    (M : MinimumThreeUnitPlacedMasks A b t U)
    {T g : Fin 18→ℝ} (marker : MinimumLateUnitMarker A b T) (gU : g∈U)
    {Q : ℝ[X]} (rel : MinimumLateUnitRelation A T g w Q)
    (Qne : Q≠0) (Qdeg : Q.natDegree≤2) : False := by
  have flags := actual_minimum_prefix_numerator_flags strict ho f6 last D F prot Head w4 quiet
    M marker gU rel
  have zeroLoud := (actual_minimum_prefix_exterior_reads strict ho f6 last D F prot Head w4 quiet
    M marker gU rel).1
  obtain ⟨P⟩ := actual_minimum_common_normalized_model strict ho f6 last D F prot Head inside
    w4 quiet M marker gU rel Qne Qdeg
  have eight := (actual_minimum_literal_split_count strict ho f6 F Head w4 quiet M flags
    P.shared P.sharedRoots).2
  obtain ⟨C⟩ := actual_minimum_literal_central_cuts strict last prot w4 M flags zeroLoud
    P.shared P.sharedRoots P.ties eight
  let O := minimumLiteralOpeningLabels M P.shared C.j.val
  have cap := actual_minimum_central_at_most_one_unbegun P strict last prot Head w4
    flags zeroLoud Qdeg C
  change (P.shared \ O).card≤1 at cap
  by_cases empty : (P.shared \ O).card=0
  · have eq : P.shared \ O=∅ := Finset.card_eq_zero.mp empty
    have all : O=P.shared := Finset.Subset.antisymm (minimum_literal_opening_subset M P.shared _)
      (Finset.sdiff_eq_empty_iff_subset.mp eq)
    exact actual_minimum_zero_free_central_false P strict last prot Head w4 marker gU rel
      flags zeroLoud Qdeg C all
  · have one : (P.shared \ O).card=1 := by omega
    obtain ⟨γ,form⟩ := Finset.card_eq_one.mp one
    exact actual_minimum_one_unbegun_central_false P strict last prot Head w4 marker gU rel
      flags zeroLoud Qdeg C form

#print axioms actual_real_minimum_nonzero_numerator_false

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
