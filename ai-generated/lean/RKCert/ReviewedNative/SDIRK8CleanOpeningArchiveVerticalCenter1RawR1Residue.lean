module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1ColumnCollect
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1CompactCofactors
public import RKCert.ReviewedNative.IntegerPackedExprEquality

@[expose] public section

/-! One actual raw center-one cofactor, slot 1: negative determinant of columns 0, 2, 3.
The signed carry only uses 1031, not
the complement modulus or any cofactor pivot. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter1Sparse
open NormalizedTable IntegerPolyRootReplay IntegerPolyRootReplay.Packing
open VerticalCenter2Coefficients (prime_int_zero)

def centerOneR1Residue : ZP := [0, 0, 0, 0, 0, 503, 851, 791, 929, 199, 233, 383, 998, 130, 287, 199, 284, 526, 69, 365, 62, 448, 617]
private def r1Carry : ZP := [0, 0, 0, 0, 57776, 91128, -247525, -393903, -120604, -1152479, 213877, -123935, 854383, 2493455, 2828865, 2276209, 3010443, 1247929, 974555, 635834, -963676, -292942, -499008, -529905, -332633]

private theorem center_one_r1_check :
    equalCheck 281474976710656 (centerOneCompactRawThree centerOneAllColumnResidues (1:Fin 3))
      (.plus (.atom centerOneR1Residue) (.coeff 1031 (.atom r1Carry)))=true := by
  decide

theorem actual_center_one_raw_r1_residue {R : Type*} [CommRing R]
    (f : PointField→+*R) (g : R) :
    archiveRawNormalizedR g (559:R) (1:R) 1=eval centerOneR1Residue g := by
  have read : Packing.read g (centerOneCompactRawThree centerOneAllColumnResidues (1:Fin 3))=
      eval centerOneR1Residue g := by
    simpa only [Packing.read,prime_int_zero f,zero_mul,add_zero] using eq_of_packed g center_one_r1_check
  exact (actual_center_one_compact_raw_three_of_fit g centerOneAllColumnResidues
    (actual_center_one_all_entries f g) 1).trans read

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter1Sparse
