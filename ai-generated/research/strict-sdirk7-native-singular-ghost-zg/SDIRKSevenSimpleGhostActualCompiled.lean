module
public import SDIRKSevenSimpleGhostActual
public import SDIRKSevenSimpleGhostLeaf

@[expose] public section
namespace RKResearch.Certified.Graded.SDIRKSeven.Border

open RKResearch RKResearch.Certified.MixedResidue.AAFour
open scoped Matrix

variable {K : Type} [Field K] [CharZero K]
variable {A : Matrix (Fin 8) (Fin 8) K} {b : Fin 8→K} {γ : K}

theorem simpleGhostReplays_compiled : SimpleGhostReplays :=
  ⟨simpleGhostAZ,simpleGhostZG,simpleGhostAG⟩

theorem actual_kappa_zero_rear_live_arithmetic
    (ho : HasOrder 7 A b) (ha : A.IsLowerTriangular) (hd : ∀ i,A i i=γ)
    (hγ : γ≠0) (k : arithmeticKappa (frontFirstGap γ A)=0) :
    b 5≠0 ∧ RearArithmeticPhase γ A b :=
  actual_kappa_zero_rear_live_arithmetic_of_replays simpleGhostReplays_compiled ho ha hd hγ k

#print axioms actual_kappa_zero_rear_live_arithmetic
end RKResearch.Certified.Graded.SDIRKSeven.Border
end
