module

public import RKCert.ReviewedNative.Chronological.WordRankBudget
import RKCert.ReviewedNative.ChangeCoefficients
import RKPaidGradeFiveSurplus
import Lean.Elab.Tactic.Omega

public section

namespace RKResearch

open Certified.Graded Certified.Graded.ForwardPaid

/-- Ordinary explicit order pays an additional forward dimension at
grade five. Only the rank count is performed in a residue field. -/
theorem HasOrder.erk_two_sided_stages {R : Type*} [CommRing R] [Nontrivial R] {s p : ℕ}
    {A : Matrix (Fin s) (Fin s) R} {b : Fin s → R}
    (ho : HasOrder p A b) (strict : ∀ i j, i ≤ j → A i j = 0) (hp : 10 ≤ p) (m : ℕ) :
    (p+1)/2 + 2 + wordRankCharge 1 m (p/2) + wordRankCharge 1 m ((p-1)/2) ≤ s := by
  apply ho.strict_lower_triangular_of_all_fields strict
  intro K _ T w st ord
  have budget := erk_two_sided_of_rank st ord (t:=4) (by omega) (by omega) m
  simp only [Nat.reduceAdd] at budget
  have := original_grade_five_surplus_paid st ord hp
  have := wordRankCharge_small le_rfl m (j:=5) le_rfl
  omega

end RKResearch
