module

public import AuditSDIRK8DefectCubic

public section

namespace RKResearch.Certified.SDIRK8ACWordWitness

open ConstructorInternal
open IntegerPolyRootReplay.RationalResidue

/-- The defect on the middle head slot reads the actual cubic over its
unsigned head weight numerator. Its denominator is nonzero by
`eval_headL_ne_zero root (4 : Fin 5)`. -/
theorem eval_center_defect_product {K : Type*} [Field K] [CharZero K] {y : K}
    (root : IntegerPolyRootReplay.eval P y = 0) :
    qEval (vecAt factorHeads.2 4) y * qEval (vecAt selectedDefect 4) y =
      (selectedDefectNumerator y).eval (qEval mSeed y) := by
  have h := eval_defect_later root (4 : Fin 10) (by decide)
  rw [ite_eq_left (by decide : (4 : Fin 10).val < 5)] at h
  change qEval (vecAt selectedDefect 4) y =
    (selectedDefectNumerator y).eval (qEval mSeed y) * qEval (vecAt runningRecips 9) y at h
  have r := LegacyInverse.eval_constructor_slot_mul root (9 : Fin 12)
  change qEval (vecAt runningRecips 9) y *
    qEval ((allFactors factorHeads.1 factorHeads.2).getD 9 []) y = 1 at r
  have slot : (allFactors factorHeads.1 factorHeads.2).getD 9 [] = vecAt factorHeads.2 4 :=
    LegacyInverse.constructor_factor_L (4 : Fin 5)
  rw [slot] at r
  rw [h, mul_comm (qEval (vecAt factorHeads.2 4) y), mul_assoc, r, mul_one]

end RKResearch.Certified.SDIRK8ACWordWitness
