module

public import AuditSDIRK8ForkLeaves
public import RKCert.ReviewedNative.MonicHornerModularNonzero
import Mathlib.Tactic.NormNum.Prime

@[expose] public section

namespace RKResearch.Certified.SDIRK8ACWordWitness.ForkGate

open IntegerPolyRootReplay

/-- The cleared ordinary-square cofactor numerator is nonzero at every
root, even outside the real selector bracket. -/
theorem numerator_ne_zero {K : Type*} [Field K] [CharZero K] {y : K}
    (root : eval P y = 0) : Packing.read y numerator ≠ 0 := by
  refine eval_nonzero_of_prime_gate (p := 19) (by norm_num)
    (eval_X_monic (d := 28) (by decide +kernel) (by decide +kernel))
    numerator ?_ root
  intro F _ _ z hP hz
  have h19 : (19 : F) = 0 := CharP.cast_eq_zero F 19
  have e := eval_mod19 hP h19
  rw [hz, zero_mul] at e
  exact zero_ne_one e

#print axioms numerator_ne_zero
end RKResearch.Certified.SDIRK8ACWordWitness.ForkGate
