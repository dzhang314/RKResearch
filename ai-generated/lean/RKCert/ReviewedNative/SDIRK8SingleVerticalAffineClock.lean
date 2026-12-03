module

public import RKCert.ReviewedNative.SDIRK8SingleVerticalSexticCircuit
import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace RKResearch.Certified.Graded.DepthNine.Hybrid.PaidSextic
open GradedPathHeight.MiddlePencil
variable {K : Type*} [Field K]

/-- The entire strict determinant is affine in the regular end's local fourth abscissa. -/
theorem strict_original_affine (front : Bool) (g t u a : K) :
    matrixGate (litCell front g t u a) .strict =
      matrixGate (litCell front g t u 0) .strict +
        a*(matrixGate (litCell front g t u 1) .strict-matrixGate (litCell front g t u 0) .strict) := by
  cases front with
  | false =>
    simp only [gate_is_original,adjusted]
    linear_combination (40320:K)^2*gate_affine .strict false g t u a
  | true =>
    simp only [gate_is_original,adjusted,sub_zero,sub_self]
    linear_combination (40320:K)^2*gate_affine .strict true g t u (1-a)

/-- The denominator is asserted nonzero, not merely used in a total division operation. -/
def FourthAbscissa (d : CellData) (g v a : K) : Prop :=
  let E₀ := matrixGate (modelTable d g v 0) .strict
  let E₁ := matrixGate (modelTable d g v 1) .strict
  E₁-E₀ ≠ 0 ∧ a= -E₀/(E₁-E₀)

theorem from_original_strict (d : CellData) (front : Bool) (g t u v a : K)
    (tab : ∀ z,litCell front g t u z = modelTable d g v z)
    (zero : gateAt .strict front g t u (if front then 1-a else a) = 0)
    (live : matrixGate (modelTable d g v 1) .strict - matrixGate (modelTable d g v 0) .strict ≠ 0) :
    FourthAbscissa d g v a := by
  have obs : matrixGate (litCell front g t u a) .strict=0 := by
    rw [gate_is_original]
    cases front with
    | false =>
      change (40320:K)^2*gateAt .strict false g t u a=0
      rw [show gateAt .strict false g t u a=0 from zero,mul_zero]
    | true =>
      change (40320:K)^2*gateAt .strict true g t u (1-a)=0
      rw [show gateAt .strict true g t u (1-a)=0 from zero,mul_zero]
  have e := (strict_original_affine front g t u a).symm.trans obs
  rw [tab 0,tab 1] at e
  refine ⟨live,(eq_div_iff live).mpr ?_⟩
  linear_combination e

end RKResearch.Certified.Graded.DepthNine.Hybrid.PaidSextic
