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

def dMode (z : ℝ) : ℝ[X] := ((copyHull 0 1 z)^2).derivative
def modeCoef (z : ℝ) : ℝ := (12*p6 z)⁻¹

def dModeCoeffs (z : ℝ) : Fin 6→ℝ := ![0,((2:ℝ)*z^2),((-6:ℝ)*z + (-6:ℝ)*z^2),((4:ℝ) + (16:ℝ)*z + (4:ℝ)*z^2),((-10:ℝ) + (-10:ℝ)*z),((6:ℝ))]
theorem dModeCoeffs_sound (z : ℝ) : pOf (dModeCoeffs z)=dMode z := by
  norm_num [pOf,dMode,copyHull,dModeCoeffs,Fin.sum_univ_succ,derivative_pow,derivative_mul,
    derivative_sub,derivative_X,derivative_C,map_add,map_sub,map_mul,map_pow,map_neg,C_ofNat] <;> ring

theorem norm_decode_mode0 (z : ℝ) (P0 : OldPoles z) :
    normD z *ᵥ ((normC z)^0*normH z) = 0 := by
  funext i
  fin_cases i <;>
    norm_num [Matrix.mulVec,dotProduct,Fin.sum_univ_succ,Pi.smul_apply,Pi.mul_apply,Pi.pow_apply,
      Pi.one_apply,Pi.zero_apply,smul_eq_mul,normD,normC,normH,modeCoef,dModeCoeffs] <;>
    field_simp [P0.nz0, P0.nz1, P0.nz2, P0.nz3, P0.nz4, P0.nz5, P0.nz6] <;>
    (simp only [p0,p1,p2,p3,p4,p5,p6] <;> ring)

theorem norm_decode_mode1 (z : ℝ) (P0 : OldPoles z) :
    normD z *ᵥ ((normC z)^1*normH z) = 0 := by
  funext i
  fin_cases i <;>
    norm_num [Matrix.mulVec,dotProduct,Fin.sum_univ_succ,Pi.smul_apply,Pi.mul_apply,Pi.pow_apply,
      Pi.one_apply,Pi.zero_apply,smul_eq_mul,normD,normC,normH,modeCoef,dModeCoeffs] <;>
    field_simp [P0.nz0, P0.nz1, P0.nz2, P0.nz3, P0.nz4, P0.nz5, P0.nz6] <;>
    (simp only [p0,p1,p2,p3,p4,p5,p6] <;> ring)

theorem norm_decode_mode2 (z : ℝ) (P0 : OldPoles z) :
    normD z *ᵥ ((normC z)^2*normH z) = modeCoef z • dModeCoeffs z := by
  funext i
  fin_cases i <;>
    norm_num [Matrix.mulVec,dotProduct,Fin.sum_univ_succ,Pi.smul_apply,Pi.mul_apply,Pi.pow_apply,
      Pi.one_apply,Pi.zero_apply,smul_eq_mul,normD,normC,normH,modeCoef,dModeCoeffs] <;>
    field_simp [P0.nz0, P0.nz1, P0.nz2, P0.nz3, P0.nz4, P0.nz5, P0.nz6] <;>
    (simp only [p0,p1,p2,p3,p4,p5,p6] <;> ring)

#print axioms norm_decode_mode2

end
end RKResearch.Certified.Graded.DIRK13Old
