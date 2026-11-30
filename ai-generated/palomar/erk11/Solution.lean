module

public import Mathlib.Basic.Real.Basic
public import RKResearch.ERK
public import RKCert.ReviewedNative.ERK11UnrestrictedStageFloor
public import ActualExact17

public section

/-- Every real explicit tableau satisfying all order conditions through
eleven has at least seventeen stages. No sign, node, or simplifying
assumptions are imposed. -/
theorem erk_order_eleven_lower (s : ℕ) (A : Matrix (Fin s) (Fin s) ℝ)
    (b : Fin s → ℝ) (hA : RKResearch.ERK A)
    (h : RKResearch.HasOrder 11 A b) : 17 ≤ s := by
  exact RKResearch.Certified.Graded.ERK11BudgetFive.order_eleven_at_least_seventeen
    (fun _ _ hij => hA hij) h

/-- A strictly explicit real seventeen-stage tableau attains order eleven
and fails at least one order-twelve condition. -/
theorem erk_order_eleven_attained :
    ∃ (A : Matrix (Fin 17) (Fin 17) ℝ) (b : Fin 17 → ℝ),
      RKResearch.ERK A ∧ RKResearch.HasOrder 11 A b ∧
        ¬ RKResearch.HasOrder 12 A b := by
  exact ⟨ERKPhysical.A, ERKPhysical.b, ERKPhysical.strict,
    ERKPhysical.BetaTables.exactOrdinary17_11⟩

#print axioms erk_order_eleven_lower
#print axioms erk_order_eleven_attained
