module

public import D13OldBankData

@[expose] public section

namespace RKResearch.Certified.Graded.DIRK13Old

open D13RationalRoot.PhysicalIntervals
open RKResearch.Certified.Graded.DIRK13Density
open RKResearch.Certified.Graded.DIRK13Hermite
open Polynomial
open scoped Polynomial Matrix BigOperators
open DualMoment11.Jacobi (primitive primitive_monomial)
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 100000000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false

theorem norm_decode_power2 (z : ℝ) (P0 : OldPoles z) :
    normD z *ᵥ (normC z)^2 = Pi.single (2:Fin 6) 1 := by
  funext j
  fin_cases j <;>
    norm_num [Matrix.mulVec,dotProduct,Fin.sum_univ_succ,Pi.single_apply,Pi.pow_apply,Pi.one_apply,normD,normC] <;>
    field_simp [P0.nz0, P0.nz1, P0.nz2, P0.nz3, P0.nz4, P0.nz5, P0.nz6] <;>
    (simp only [p0,p1,p2,p3,p4,p5,p6] <;> ring)

theorem norm_decode_power3 (z : ℝ) (P0 : OldPoles z) :
    normD z *ᵥ (normC z)^3 = Pi.single (3:Fin 6) 1 := by
  funext j
  fin_cases j <;>
    norm_num [Matrix.mulVec,dotProduct,Fin.sum_univ_succ,Pi.single_apply,Pi.pow_apply,Pi.one_apply,normD,normC] <;>
    field_simp [P0.nz0, P0.nz1, P0.nz2, P0.nz3, P0.nz4, P0.nz5, P0.nz6] <;>
    (simp only [p0,p1,p2,p3,p4,p5,p6] <;> ring)


end
end RKResearch.Certified.Graded.DIRK13Old
