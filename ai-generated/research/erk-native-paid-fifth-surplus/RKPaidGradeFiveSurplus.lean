module

public import RKPaidGradeFiveIndependent
public import RKPaidGradeFiveDependent
public import RKCert.ReviewedNative.OddHorizon

import Lean.Elab.Tactic.Omega

@[expose] public section

/-! A separated explicit stage algebra needs five true fifth-grade
defects as soon as the integers 1 through 5 are units. The source need
not carry an output rule. -/

namespace RKResearch.Certified.Graded.ForwardPaid

open RKResearch Module

variable {K : Type*} [Field K] {s p : ℕ}
variable {A : Matrix (Fin s) (Fin s) K} {b : Fin s → K}

/-- Both quadratic-line cases close on the separated stage algebra. -/
theorem separated_grade_five_surplus_paid (ha : ∀ i j,i≤j → A i j=0)
    (units : NaturalUnits K p) (pay : 5≤p) (sep : PolySeparated A 5) :
    5≤finrank K (zeroSpace A 5) := by
  by_cases dep : diag (nodes A) (normalizedForwardDefect A 1)∈Submodule.span K {normalizedForwardDefect A 1}
  · exact paid_grade_five_surplus_of_dependent_quadratic ha units pay sep dep
  · exact paid_grade_five_surplus_of_independent_quadratic ha units pay sep dep

/-- Actual explicit order at least ten earns the finite units and the
even-middle separation, no sign or characteristic-zero assumption. -/
theorem original_grade_five_surplus_paid (ha : ∀ i j,i≤j → A i j=0)
    (ho : HasOrder p A b) (pay : 10≤p) :
    5≤finrank K (zeroSpace A 5) := by
  cases s with
  | zero =>
    obtain ⟨i,_⟩ := Reverse.exists_lastActive ho (by omega)
    exact Fin.elim0 i
  | succ m =>
    exact separated_grade_five_surplus_paid ha (naturalUnits_of_order ho) (by omega)
      (PolySeparated.of_coeff (explicit_coeff_separated ha ho (q:=5) (by omega)))

end RKResearch.Certified.Graded.ForwardPaid
