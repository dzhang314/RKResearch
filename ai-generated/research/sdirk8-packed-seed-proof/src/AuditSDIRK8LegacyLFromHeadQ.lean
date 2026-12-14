module

public import AuditSDIRK8CenteredMomentSemantic
public import AuditSDIRK8LegacyL
public import AuditSDIRK8WeightNumRead

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

public section

namespace RKResearch.Certified.SDIRK8ACWordWitness.CenteredF

open IntegerPolyRootReplay IntegerPolyRootReplay.RationalResidue
open ConstructorInternal (vecAt factorHeads)
open IntegerGuard (D Dlambda ld weightDen weightNum)

/-- Cleared relation for the five actual old L factors. Only the common
integer scales are canceled; the center clock can be zero. -/
theorem eval_legacy_L_from_headQ {K : Type*} [Field K] [CharZero K] {y : K}
    (root : eval P y = 0) (i : Fin 5) :
    (161280*(D : K)^9*(Dlambda : K)) * qEval (vecAt factorHeads.2 i.val) y =
      headCenter y i*((dInt : K)^8*(headQ i).read y) := by
  have hL := LegacyRead.eval_legacy_L_eq_weightNum_fraction root i
  have hW := IntegerGuard.eval_weightNum_fraction_reflected root i false
  change qEval (fractions weightDen (weightNum i.val)) y =
    (headCenter y i/(2*(D : K))) *
      (qEval lambdaSeed y + headH y i/(80640*(D : K)^8)) at hW
  have hl : eval ld y = (Dlambda : K)*qEval lambdaSeed y :=
    eval_clearDen Dlambda lambdaSeed y (denominator_dvd lambdaSeed)
  have hInt : (lambdaInt : K) = (Dlambda : K) := by
    simp only [lambdaInt, Int.ofNat_eq_natCast, Int.cast_natCast]
  have hD : (D : K) ≠ 0 := Nat.cast_ne_zero.mpr (denominator_ne_zero _)
  rw [hL, hW, eval_headQ root, hInt, hl]
  field_simp [hD]
  ring

end RKResearch.Certified.SDIRK8ACWordWitness.CenteredF
