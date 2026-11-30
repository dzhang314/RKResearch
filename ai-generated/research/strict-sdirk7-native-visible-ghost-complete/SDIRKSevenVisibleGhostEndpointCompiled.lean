module
public import SDIRKSevenVisibleGhostEndpoint
public import SDIRKSevenVisibleGhostExactLeaf
public import SDIRKSevenVisibleMixedCompiled

@[expose] public section
namespace RKResearch.Certified.Graded.SDIRKSeven.Border

open RKResearch
open RKResearch.Certified.Graded
open RKResearch.Certified.MixedResidue
open RKResearch.Certified.MixedResidue.AAFour
open scoped Matrix

variable {K : Type} [Field K] [CharZero K]
variable {A : Matrix (Fin 8) (Fin 8) K} {b : Fin 8→K} {γ : K}

theorem visibleGhostExactReplays_compiled : VisibleGhostExactReplays :=
  ⟨ghostExact0_passed,ghostExact1_passed,ghostExact2_passed,ghostExact3_passed⟩

theorem actual_weighted_seed_zero_of_ghost
    (ho : HasOrder 7 A b) (ha : A.IsLowerTriangular) (hd : ∀ i,A i i=γ)
    (hγ : γ≠0) (ghost : 0<(ghostSet b).card) : weightedSeed A b=0 :=
  actual_weighted_seed_zero_of_ghost_of_replays visibleGhostExactReplays_compiled
    compiledLiteralReceipt repeatCompiledReceipt ho ha hd hγ ghost

theorem actual_first_weight_zero_of_ghost
    (ho : HasOrder 7 A b) (ha : A.IsLowerTriangular) (hd : ∀ i,A i i=γ)
    (hγ : γ≠0) (ghost : 0<(ghostSet b).card) : b 0=0 :=
  actual_first_weight_zero_of_ghost_of_replays visibleGhostExactReplays_compiled
    compiledLiteralReceipt repeatCompiledReceipt ho ha hd hγ ghost

#print axioms actual_weighted_seed_zero_of_ghost
#print axioms actual_first_weight_zero_of_ghost
end RKResearch.Certified.Graded.SDIRKSeven.Border
end
