module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1RawR2Residue
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1CubicLift
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

/-! The exact retained rear R2 is already a degree-24 residue
polynomial. Only its short Bézout test at the actual oriented
cubic is needed; no fresh exterior projection is performed. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
open NormalizedTable IntegerPolyRootReplay IntegerPolyRootReplay.Packing
open VerticalCenter1Model (centerOneCubic center_one_cubic_map)
open VerticalCenter1Sparse (centerOneR2Residue actual_center_one_raw_r2_residue)
open VerticalCenter2Coefficients (prime_int_zero)

variable {R : Type*} [CommRing R]

def i38UnscaledCenterOneMonic : ZP := [904,900,30,1]

theorem i38_unscaled_center_one_monic_factor (f : PointField→+*R) (x : R) :
    centerOneCubic (559:R) x=(439:R)*eval i38UnscaledCenterOneMonic x := by
  have hp : (1031:R)=0 := by simpa only [Int.cast_ofNat] using prime_int_zero f
  simp only [centerOneCubic,i38UnscaledCenterOneMonic,IntegerPolyRootReplay.eval,
    Int.cast_ofNat,Int.cast_one,mul_zero,add_zero]
  linear_combination (x^3+570*x^2-780*x-325)*hp

theorem i38_unscaled_center_one_monic_root [IsDomain R] (f : PointField→+*R) (x : R)
    (root : centerOneCubic (559:R) x=0) : eval i38UnscaledCenterOneMonic x=0 := by
  have hp : (1031:R)=0 := by simpa only [Int.cast_ofNat] using prime_int_zero f
  have inv : (439:R)*876=1 := by linear_combination (373:R)*hp
  have u : IsUnit (439:R) := isUnit_iff_exists_inv.mpr ⟨876,inv⟩
  rw [i38_unscaled_center_one_monic_factor f x] at root
  exact (mul_eq_zero.mp root).resolve_left u.ne_zero

def i38RearR2RemainderRHS (quot rem carry : ZP) : Expr :=
  .plus (.plus (.times (.atom i38UnscaledCenterOneMonic) (.atom quot)) (.atom rem))
    (.coeff 1031 (.atom carry))

def i38RearR2BezoutLHS (rem inv mult : ZP) : Expr :=
  .plus (.times (.atom rem) (.atom inv)) (.times (.atom i38UnscaledCenterOneMonic) (.atom mult))

def i38RearR2BezoutRHS (carry : ZP) : Expr :=
  .plus (.atom [1]) (.coeff 1031 (.atom carry))

theorem i38_center_one_rear_R2_residue_unit_of_checks [IsDomain R]
    (f : PointField→+*R) (x : R) (root : centerOneCubic (559:R) x=0)
    (base : ℕ) (quot rem carry inv mult carryInv : ZP)
    (readCheck : equalCheck base (.atom centerOneR2Residue)
      (i38RearR2RemainderRHS quot rem carry)=true)
    (idCheck : equalCheck base (i38RearR2BezoutLHS rem inv mult)
      (i38RearR2BezoutRHS carryInv)=true) :
    IsUnit (archiveRawNormalizedR x (559:R) (1:R) 2) := by
  have m:=i38_unscaled_center_one_monic_root f x root
  have rd : eval centerOneR2Residue x=eval rem x := by
    simpa only [i38RearR2RemainderRHS,Packing.read,m,prime_int_zero f,zero_mul,zero_add,add_zero]
      using eq_of_packed x readCheck
  have id : eval rem x*eval inv x=(1:R) := by
    simpa only [i38RearR2BezoutLHS,i38RearR2BezoutRHS,Packing.read,m,prime_int_zero f,
      zero_mul,add_zero,IntegerPolyRootReplay.eval,Int.cast_one,mul_zero]
      using eq_of_packed x idCheck
  rw [actual_center_one_raw_r2_residue f x,rd]
  exact isUnit_iff_exists_inv.mpr ⟨eval inv x,id⟩

theorem i38_center_one_rear_R2_unit_of_checks [IsLocalRing R]
    (f : PointField→+*IsLocalRing.ResidueField R) (a u : R)
    (orientation : IsLocalRing.residue R u=559) (root : centerOneCubic u a=0)
    (base : ℕ) (quot rem carry inv mult carryInv : ZP)
    (readCheck : equalCheck base (.atom centerOneR2Residue)
      (i38RearR2RemainderRHS quot rem carry)=true)
    (idCheck : equalCheck base (i38RearR2BezoutLHS rem inv mult)
      (i38RearR2BezoutRHS carryInv)=true) :
    IsUnit (archiveRawNormalizedR a u (1:R) 2) := by
  let ρ:=IsLocalRing.residue R
  have root' : centerOneCubic (559:IsLocalRing.ResidueField R) (ρ a)=0 := by
    have e:=congrArg ρ root
    rw [center_one_cubic_map,map_zero,orientation] at e
    exact e
  apply (IsLocalRing.residue_ne_zero_iff_isUnit _).mp
  change ρ (archiveRawNormalizedR a u 1 2)≠0
  rw [archive_raw_normalized_R_map,orientation,map_one]
  exact (i38_center_one_rear_R2_residue_unit_of_checks f (ρ a) root'
    base quot rem carry inv mult carryInv readCheck idCheck).ne_zero

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
