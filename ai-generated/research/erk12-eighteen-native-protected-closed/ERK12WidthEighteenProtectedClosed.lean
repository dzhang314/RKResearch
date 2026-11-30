module
public import ERK12BetaOneWideExit
public import ERK12WidthEighteenUnmarkedBetaPrefix

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse WeightedNative
open scoped Matrix
noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

/-- The weight-one exception needed here is the actual h-preserving
prefix, not the unknown general weighted order-eleven floor. -/
theorem actual_sharp_beta_penultimate_nonzero
    (ha : ∀ i j,i≤j→A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=7) :
    mat A.transpose b penultimate18≠0 := by
  intro zero
  have E := actual_sharp_exceptional_beta_prefix ha ho f6 zero
  exact beta_one_at_least_five_labels_false
    (prefix_strict_lower ha betaPrefixLength) E.paid (by decide) E.count

/-- Both protected final successors are earned unconditionally from
the original sharp rooted tableau, with no external weighted-floor
provider and no reverse order assumption. -/
theorem actual_sharp_protected_successors_native
    (ha : ∀ i j,i≤j→A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=7) :
    SharpProtectedSuccessors A b :=
  actual_sharp_protected_of_beta ha ho f6 (actual_sharp_beta_penultimate_nonzero ha ho f6)

#print axioms actual_sharp_beta_penultimate_nonzero
#print axioms actual_sharp_protected_successors_native

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
