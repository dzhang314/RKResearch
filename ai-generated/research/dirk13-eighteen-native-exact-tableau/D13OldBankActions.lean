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

theorem norm_A_power0 (z : ℝ) (P0 : OldPoles z) :
    mat (normA z) ((normC z)^0)=(fun i=>(normC z i)^1/1) := by
  ext i
  fin_cases i <;>
    norm_num [mat_apply,Matrix.mulVec,dotProduct,Pi.pow_apply,Pi.mul_apply,Pi.one_apply,Fin.sum_univ_succ,normA,normD,normC,normH] <;>
    field_simp [P0.nz0, P0.nz1, P0.nz2, P0.nz3, P0.nz4, P0.nz5, P0.nz6] <;>
    (simp only [p0,p1,p2,p3,p4,p5,p6] <;> ring)

theorem norm_A_power1 (z : ℝ) (P0 : OldPoles z) :
    mat (normA z) ((normC z)^1)=(fun i=>(normC z i)^2/2) := by
  ext i
  fin_cases i <;>
    norm_num [mat_apply,Matrix.mulVec,dotProduct,Pi.pow_apply,Pi.mul_apply,Pi.one_apply,Fin.sum_univ_succ,normA,normD,normC,normH] <;>
    field_simp [P0.nz0, P0.nz1, P0.nz2, P0.nz3, P0.nz4, P0.nz5, P0.nz6] <;>
    (simp only [p0,p1,p2,p3,p4,p5,p6] <;> ring)

theorem norm_A_power2 (z : ℝ) (P0 : OldPoles z) :
    mat (normA z) ((normC z)^2)=(fun i=>(normC z i)^3/3+normH z i) := by
  ext i
  fin_cases i <;>
    norm_num [mat_apply,Matrix.mulVec,dotProduct,Pi.pow_apply,Pi.mul_apply,Pi.one_apply,Fin.sum_univ_succ,normA,normD,normC,normH] <;>
    field_simp [P0.nz0, P0.nz1, P0.nz2, P0.nz3, P0.nz4, P0.nz5, P0.nz6] <;>
    (simp only [p0,p1,p2,p3,p4,p5,p6] <;> ring)

theorem norm_A_power3 (z : ℝ) (P0 : OldPoles z) :
    mat (normA z) ((normC z)^3)=(fun i=>(normC z i)^4/4+normH z i*(3*normC z i/2)) := by
  ext i
  fin_cases i <;>
    norm_num [mat_apply,Matrix.mulVec,dotProduct,Pi.pow_apply,Pi.mul_apply,Pi.one_apply,Fin.sum_univ_succ,normA,normD,normC,normH] <;>
    field_simp [P0.nz0, P0.nz1, P0.nz2, P0.nz3, P0.nz4, P0.nz5, P0.nz6] <;>
    (simp only [p0,p1,p2,p3,p4,p5,p6] <;> ring)

theorem norm_A_power4 (z : ℝ) (P0 : OldPoles z) :
    mat (normA z) ((normC z)^4)=(fun i=>(normC z i)^5/5+normH z i*(3*(normC z i)^2-normC z i+7/40)) := by
  ext i
  fin_cases i <;>
    norm_num [mat_apply,Matrix.mulVec,dotProduct,Pi.pow_apply,Pi.mul_apply,Pi.one_apply,Fin.sum_univ_succ,normA,normD,normC,normH] <;>
    field_simp [P0.nz0, P0.nz1, P0.nz2, P0.nz3, P0.nz4, P0.nz5, P0.nz6] <;>
    (simp only [p0,p1,p2,p3,p4,p5,p6] <;> ring)

theorem norm_A_mode0 (z : ℝ) (P0 : OldPoles z) :
    mat (normA z) (normH z) = fun i=>normH z i*((5-14*normC z i)/12) := by
  ext i
  fin_cases i <;>
    norm_num [mat_apply,Matrix.mulVec,dotProduct,Pi.pow_apply,Pi.mul_apply,Pi.one_apply,Fin.sum_univ_succ,normA,normD,normC,normH] <;>
    field_simp [P0.nz0, P0.nz1, P0.nz2, P0.nz3, P0.nz4, P0.nz5, P0.nz6] <;>
    (simp only [p0,p1,p2,p3,p4,p5,p6] <;> ring)

theorem norm_A_mode1 (z : ℝ) (P0 : OldPoles z) :
    mat (normA z) (normC z*normH z) = fun i=>normH z i*((1-8*(normC z i)^2)/16) := by
  ext i
  fin_cases i <;>
    norm_num [mat_apply,Matrix.mulVec,dotProduct,Pi.pow_apply,Pi.mul_apply,Pi.one_apply,Fin.sum_univ_succ,normA,normD,normC,normH] <;>
    field_simp [P0.nz0, P0.nz1, P0.nz2, P0.nz3, P0.nz4, P0.nz5, P0.nz6] <;>
    (simp only [p0,p1,p2,p3,p4,p5,p6] <;> ring)

#print axioms norm_A_power4
#print axioms norm_A_mode1

end
end RKResearch.Certified.Graded.DIRK13Old
