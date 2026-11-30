module
public import SDIRKSevenAAJetSound

@[expose] public section
namespace RKResearch.Certified.MixedResidue.AAFour
open Polynomial

/-- Pays the exact S=3 multiplicity in G over integers, before reduction.
There is no tableau premise and no modular multiplicity extrapolation. -/
theorem aa_sum_three_pow_dvd_of_replay (replay : hensel3Passed=true) :
    ((X:ℤ[X])-3)^10 ∣ aaJointResultant := by
  have h : jetZero hensel3Front=true ∧ jetZero hensel3Rear=true :=
    (Bool.and_eq_true _ _).mp replay
  exact aa_translated_power_dvd_of_reciprocal_tapes 3 8 hensel3Root h.1 h.2

#print axioms aa_sum_three_pow_dvd_of_replay

end RKResearch.Certified.MixedResidue.AAFour
end
