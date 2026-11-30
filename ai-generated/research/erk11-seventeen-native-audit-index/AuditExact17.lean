module

public import ActualExact17

@[expose] public section

theorem actual_strict_real_seventeen_exact_eleven :
    RKResearch.ERK ERKPhysical.A ∧
    RKResearch.HasOrder 11 ERKPhysical.A ERKPhysical.b ∧
    ¬ RKResearch.HasOrder 12 ERKPhysical.A ERKPhysical.b :=
  ⟨ERKPhysical.strict, ERKPhysical.BetaTables.exactOrdinary17_11⟩

#print axioms actual_strict_real_seventeen_exact_eleven
