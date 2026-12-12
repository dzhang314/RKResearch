module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter0FourthCofactorRead
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter0R2ResidueUnit

@[expose] public section

/-! One carry certificate for the signed fourth cofactor in the
actual oriented center-zero cubic. No other scalar is computed. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter0R3
open NormalizedTable
open VerticalCenter0Model (centerZeroCubic)
open VerticalCenter0Sparse (actual_center_zero_fourth_residue rawCenter0FourthResidue)
open VerticalCenter0R2 (orientedMonic oriented_center_zero_monic_root)
open VerticalCenter2Coefficients (prime_int_zero)
open IntegerPolyRootReplay IntegerPolyRootReplay.Packing IntegerPolyRootReplay.QuadraticAffine

variable {R : Type*} [CommRing R]

def expectedR3 : ZP := [882, 754, 322]
private def quotientR3 : ZP := [732, 792, 751, 133, 589, 1024, 774, 306, 613, 662, 780, 470, 817, 246, 582, 455, 43, 177]
private def carryR3 : ZP := [-402, -914, -1132, -783, -617, -984, -1256, -957, -750, -849, -1030, -951, -970, -799, -705, -698, -482, -251, -128, -48]

private def r3RemainderExpr : Expr :=
  .plus (.atom expectedR3) (.plus (.times (.atom orientedMonic) (.atom quotientR3))
    (.coeff 1031 (.atom carryR3)))

private theorem r3_read_check :
    equalCheck 1073741824 (.atom rawCenter0FourthResidue) r3RemainderExpr=true := by decide

theorem actual_center_zero_r3_mod_cubic (f : PointField→+*R) (x : R)
    (root : centerZeroCubic (559:R) x=0) :
    archiveRawNormalizedR x (559:R) 0 3=eval expectedR3 x := by
  have cubic:=oriented_center_zero_monic_root f x root
  rw [actual_center_zero_fourth_residue f x]
  simpa only [r3RemainderExpr,Packing.read,cubic,prime_int_zero f,zero_mul,add_zero] using
    eq_of_packed x r3_read_check

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter0R3
