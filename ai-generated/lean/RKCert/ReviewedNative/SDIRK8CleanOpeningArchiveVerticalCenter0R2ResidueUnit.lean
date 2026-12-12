module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter0ColumnCollect
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter0CubicLift
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveRawReducedMap
import Mathlib.Tactic.LinearCombination

@[expose] public section

/-! Read only R₂ at the center-zero oriented cubic. The exact
cofactor Horner read is reused; this leaf does not recompute
columns or a determinant. The modular carry and short inverse
are separate proof inputs until actual certificates are supplied. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter0R2
open NormalizedTable
open VerticalCenter2Coefficients (prime_int_zero)
open VerticalCenter0Model (centerZeroCubic)
open VerticalCenter0Sparse (actual_center_zero_cofactor_residue rawCenter0Residue)
open IntegerPolyRootReplay IntegerPolyRootReplay.Packing IntegerPolyRootReplay.QuadraticAffine

variable {R : Type*} [CommRing R]

def orientedMonic : ZP := [565,675,284,1]
def expectedR2 : ZP := [550,439,671]

theorem oriented_center_zero_cubic_monic_scale (f : PointField→+*R) (x : R) :
    centerZeroCubic (559:R) x=(290:R)*eval orientedMonic x := by
  have hp : (1031:R)=0 := by simpa only [Int.cast_ofNat] using prime_int_zero f
  simp [centerZeroCubic,orientedMonic,IntegerPolyRootReplay.eval]
  linear_combination ((-99:R)-666*x+736*x^2+2*x^3)*hp

theorem oriented_center_zero_monic_root (f : PointField→+*R) (x : R)
    (root : centerZeroCubic (559:R) x=0) : eval orientedMonic x=0 := by
  have hp : (1031:R)=0 := by simpa only [Int.cast_ofNat] using prime_int_zero f
  have inv : (290:R)*32=1 := by linear_combination (9:R)*hp
  have e : (290:R)*eval orientedMonic x=0 := by
    rw [←oriented_center_zero_cubic_monic_scale f x,root]
  linear_combination (32:R)*e-eval orientedMonic x*inv

def remainderExpression (q carry : ZP) : Expr :=
  .plus (.atom expectedR2) (.plus (.times (.atom orientedMonic) (.atom q))
    (.coeff 1031 (.atom carry)))

def bezoutExpression (inverse multiplier : ZP) : Expr :=
  .plus (.times (.atom expectedR2) (.atom inverse))
    (.times (.atom orientedMonic) (.atom multiplier))

def residueOne (carry : ZP) : Expr :=
  .plus (.atom [1]) (.coeff 1031 (.atom carry))

/-- The cofactor read is computed from the already accepted
compact original polynomial, not from an arbitrary residue list. -/
theorem actual_center_zero_r2_mod_cubic_of_check (f : PointField→+*R) (x : R)
    (root : centerZeroCubic (559:R) x=0) (base : ℕ) (q carry : ZP)
    (cert : equalCheck base (.atom (rawCenter0Residue (2:Fin 3))) (remainderExpression q carry)=true) :
    archiveRawNormalizedR x (559:R) 0 2=eval expectedR2 x := by
  have cubic:=oriented_center_zero_monic_root f x root
  have real : archiveRawNormalizedR x (559:R) (0:R) 2=eval (rawCenter0Residue (2:Fin 3)) x :=
    actual_center_zero_cofactor_residue f x (2:Fin 3)
  rw [real]
  simpa only [remainderExpression,Packing.read,cubic,prime_int_zero f,zero_mul,add_zero] using
    eq_of_packed x cert

/-- No coefficient domain assumption beyond the indicated PointField
map, and no choice of exact lifted representative enters the check. -/
theorem actual_center_zero_r2_unit_of_checks (f : PointField→+*R) (x : R)
    (root : centerZeroCubic (559:R) x=0)
    (base : ℕ) (q carry inverse multiplier carryInv : ZP)
    (readCert : equalCheck base (.atom (rawCenter0Residue (2:Fin 3))) (remainderExpression q carry)=true)
    (invCert : equalCheck base (bezoutExpression inverse multiplier) (residueOne carryInv)=true) :
    IsUnit (archiveRawNormalizedR x (559:R) 0 2) := by
  have cubic:=oriented_center_zero_monic_root f x root
  have one : eval [1] x=(1:R) := by simp [IntegerPolyRootReplay.eval]
  have inv : eval expectedR2 x*eval inverse x=1 := by
    simpa only [bezoutExpression,residueOne,Packing.read,cubic,prime_int_zero f,
      zero_mul,add_zero,one] using eq_of_packed x invCert
  rw [actual_center_zero_r2_mod_cubic_of_check f x root base q carry readCert]
  exact isUnit_iff_exists_inv.mpr ⟨_,inv⟩

/-- Transfer to the actual cofactor in the local ring. The input x
is literally its actual diagonal's residue; any exact lift with
that residue gives the same read. -/
theorem actual_oriented_center_zero_r2_unit_of_checks [IsLocalRing R]
    (f : PointField→+*IsLocalRing.ResidueField R) (g u v : R)
    (orientation : IsLocalRing.residue R u=559) (center : IsLocalRing.residue R v=0)
    (root : centerZeroCubic (559:IsLocalRing.ResidueField R) (IsLocalRing.residue R g)=0)
    (base : ℕ) (q carry inverse multiplier carryInv : ZP)
    (readCert : equalCheck base (.atom (rawCenter0Residue (2:Fin 3))) (remainderExpression q carry)=true)
    (invCert : equalCheck base (bezoutExpression inverse multiplier) (residueOne carryInv)=true) :
    IsUnit (archiveRawNormalizedR g u v 2) := by
  apply (IsLocalRing.residue_ne_zero_iff_isUnit _).mp
  rw [archive_raw_normalized_R_map,orientation,center]
  exact (actual_center_zero_r2_unit_of_checks f _ root base q carry inverse multiplier carryInv
    readCert invCert).ne_zero


private def r2Quotient : ZP := [218, 403, 193, 130, 501, 488, 465, 387, 858, 55, 275, 165, 246, 723, 913, 715, 537, 378]
private def r2Carry : ZP := [-120, -364, -430, -308, -413, -631, -712, -651, -852, -698, -423, -286, -318, -602, -1041, -1188, -1014, -756, -396, -104]
private def r2Inverse : ZP := [517, 297, 147]
private def r2Multiplier : ZP := [754, 339]
private def r2InverseCarry : ZP := [689, 1058, 971, 350, 96]

private theorem r2_read_check :
    equalCheck 1073741824 (.atom (rawCenter0Residue (2:Fin 3)))
      (remainderExpression r2Quotient r2Carry)=true := by decide

private theorem r2_inverse_check :
    equalCheck 1073741824 (bezoutExpression r2Inverse r2Multiplier)
      (residueOne r2InverseCarry)=true := by decide

theorem actual_oriented_center_zero_r2_unit [IsLocalRing R]
    (f : PointField→+*IsLocalRing.ResidueField R) (g u v : R)
    (orientation : IsLocalRing.residue R u=559) (center : IsLocalRing.residue R v=0)
    (root : centerZeroCubic (559:IsLocalRing.ResidueField R) (IsLocalRing.residue R g)=0) :
    IsUnit (archiveRawNormalizedR g u v 2) :=
  actual_oriented_center_zero_r2_unit_of_checks f g u v orientation center root
    1073741824 r2Quotient r2Carry r2Inverse r2Multiplier r2InverseCarry r2_read_check r2_inverse_check

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter0R2
