module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1ColumnCollect
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1CompactCofactors
public import RKCert.ReviewedNative.IntegerPackedExprEquality

@[expose] public section

/-! One actual raw center-one cofactor from the three already
checked compact columns. The signed carry only uses 1031, not
the complement modulus or any cofactor pivot. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter1Sparse
open NormalizedTable IntegerPolyRootReplay IntegerPolyRootReplay.Packing
open VerticalCenter2Coefficients (prime_int_zero)

def centerOneR0Residue : ZP := [0, 0, 0, 0, 0, 1018, 187, 579, 543, 636, 240, 589, 63, 326, 44, 611, 698, 687, 96, 133, 814, 366, 741]
private def r0Carry : ZP := [0, 0, 0, 0, -273792, 81410, -755736, -359130, -368104, -1189726, -157394, -885636, -1060170, -759887, -1107430, -377588, -327688, 329768, -257949, 436382, 497531, 10297, 355983, 138057, 62689]

private theorem center_one_r0_check :
    equalCheck 281474976710656 (centerOneCompactRawThree centerOneAllColumnResidues (0:Fin 3))
      (.plus (.atom centerOneR0Residue) (.coeff 1031 (.atom r0Carry)))=true := by
  decide

theorem actual_center_one_raw_r0_residue {R : Type*} [CommRing R]
    (f : PointField→+*R) (g : R) :
    archiveRawNormalizedR g (559:R) (1:R) 0=eval centerOneR0Residue g := by
  have read : Packing.read g (centerOneCompactRawThree centerOneAllColumnResidues (0:Fin 3))=
      eval centerOneR0Residue g := by
    simpa only [Packing.read,prime_int_zero f,zero_mul,add_zero] using eq_of_packed g center_one_r0_check
  exact (actual_center_one_compact_raw_three_of_fit g centerOneAllColumnResidues
    (actual_center_one_all_entries f g) 0).trans read

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter1Sparse
