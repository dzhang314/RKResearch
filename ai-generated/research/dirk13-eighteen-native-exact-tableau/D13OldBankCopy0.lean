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

theorem norm_copyEval0 (z : ℝ) (P0 : OldPoles z) (j : Fin 8) :
    (∑ k : Fin 6,normD z k j*((normC z 0)^k.val))=(if j=0 then 1 else 0) := by
  fin_cases j <;>
    norm_num [Fin.sum_univ_succ,normD,normA,normC] <;>
    field_simp [P0.nz0, P0.nz1, P0.nz2, P0.nz3, P0.nz4, P0.nz5, P0.nz6] <;>
    (simp only [p0,p1,p2,p3,p4,p5,p6] <;> ring)

theorem norm_copyJ0 (z : ℝ) (P0 : OldPoles z) (j : Fin 8) :
    (∑ k : Fin 6,normD z k j*((normC z 0)^(k.val+1)/((k.val+1:ℕ):ℝ)))=normA z 0 j := by
  fin_cases j <;>
    norm_num [Fin.sum_univ_succ,normD,normA,normC] <;>
    field_simp [P0.nz0, P0.nz1, P0.nz2, P0.nz3, P0.nz4, P0.nz5, P0.nz6] <;>
    (simp only [p0,p1,p2,p3,p4,p5,p6] <;> ring)

#print axioms norm_copyJ0

end
end RKResearch.Certified.Graded.DIRK13Old
