module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1I38RearR2Read

@[expose] public section

/-! The existing center-one R2 residue is a unit at the
oriented unscaled cubic, by two small signed packed checks. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
open NormalizedTable IntegerPolyRootReplay IntegerPolyRootReplay.Packing
open VerticalCenter1Model (centerOneCubic)
open VerticalCenter1Sparse (centerOneR2Residue)

private def rearQuotient : ZP := [164, 334, 686, 925, 421, 373, 243, 318, 949, 643, 70, 760, 561, 199, 720, 776, 198, 333, 472, 687, 636, 515]
private def rearRemainder : ZP := [208, 1011, 174]
private def rearCarry : ZP := [-144, -437, -898, -1419, -1196, -722, -551, -502, -1117, -1401, -650, -747, -1157, -686, -822, -1315, -872, -488, -711, -1024, -1171, -1027, -468, -15]
private def rearInverse : ZP := [211, 268, 363]
private def rearCubicMultiplier : ZP := [719, 760]
private def rearInverseCarry : ZP := [673, 1555, 1056, 424, 62]

private theorem i38_rear_R2_read_check :
    equalCheck 4294967296 (.atom centerOneR2Residue)
      (i38RearR2RemainderRHS rearQuotient rearRemainder rearCarry)=true := by decide

private theorem i38_rear_R2_id_check :
    equalCheck 4294967296 (i38RearR2BezoutLHS rearRemainder rearInverse rearCubicMultiplier)
      (i38RearR2BezoutRHS rearInverseCarry)=true := by decide

theorem i38_center_one_rear_R2_unit {R : Type*} [CommRing R] [IsLocalRing R]
    (f : PointField→+*IsLocalRing.ResidueField R) (a u : R)
    (orientation : IsLocalRing.residue R u=559) (root : centerOneCubic u a=0) :
    IsUnit (archiveRawNormalizedR a u (1:R) 2) :=
  i38_center_one_rear_R2_unit_of_checks f a u orientation root 4294967296
    rearQuotient rearRemainder rearCarry rearInverse rearCubicMultiplier rearInverseCarry
    i38_rear_R2_read_check i38_rear_R2_id_check

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
