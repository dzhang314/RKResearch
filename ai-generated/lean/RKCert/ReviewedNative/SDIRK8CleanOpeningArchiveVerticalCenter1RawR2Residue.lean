module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1ColumnCollect
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1CompactCofactors
public import RKCert.ReviewedNative.IntegerPackedExprEquality

@[expose] public section

/-! One actual raw center-one cofactor, slot 2: positive determinant of columns 0, 1, 3.
The signed carry only uses 1031, not
the complement modulus or any cofactor pivot. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter1Sparse
open NormalizedTable IntegerPolyRootReplay IntegerPolyRootReplay.Packing
open VerticalCenter2Coefficients (prime_int_zero)

def centerOneR2Residue : ZP := [0, 0, 0, 795, 922, 146, 846, 221, 132, 724, 618, 122, 1020, 400, 88, 270, 159, 104, 63, 292, 436, 205, 759, 621, 515]
private def r2Carry : ZP := [0, 0, -34768, 275568, 555465, 814890, 936650, 874153, 612144, 233104, -1340219, -1752918, -2108249, -1624176, -1880891, -2292369, -1086457, -1909140, -1449655, -618783, -790032, -137844, 275975, -284914, 413917, 382255, -54844]

private theorem center_one_r2_check :
    equalCheck 281474976710656 (centerOneCompactRawThree centerOneAllColumnResidues (2:Fin 3))
      (.plus (.atom centerOneR2Residue) (.coeff 1031 (.atom r2Carry)))=true := by
  decide

theorem actual_center_one_raw_r2_residue {R : Type*} [CommRing R]
    (f : PointField→+*R) (g : R) :
    archiveRawNormalizedR g (559:R) (1:R) 2=eval centerOneR2Residue g := by
  have read : Packing.read g (centerOneCompactRawThree centerOneAllColumnResidues (2:Fin 3))=
      eval centerOneR2Residue g := by
    simpa only [Packing.read,prime_int_zero f,zero_mul,add_zero] using eq_of_packed g center_one_r2_check
  exact (actual_center_one_compact_raw_three_of_fit g centerOneAllColumnResidues
    (actual_center_one_all_entries f g) 2).trans read

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter1Sparse
