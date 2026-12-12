module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter0RearNumeratorResidue
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter0RearBEResidue
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter0RearPrincipalResidue

@[expose] public section

/-! One actual ordinary rear row entry in the literal center-zero
section, using checked N and BE cuts and the principal hop cut.
No other row, minor or chart is checked. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter0Sparse
open NormalizedTable VerticalCenter0Record
open VerticalCenter2Coefficients (checkedModBlocks read_mod_blocks prime_int_zero)
open IntegerPolyRootReplay

def centerZeroRow2ZRemainderBlocks : List ZP := [[792, 120, 265, 308, 191, 391], [781, 742, 796, 237, 193, 624], [707, 672, 977, 769, 735, 996], [151, 245, 702, 513, 353, 924], [655, 978, 401]]
def centerZeroRow2ZRemainder : ZP := centerZeroRow2ZRemainderBlocks.flatten
private def quotient : List ZP := [[891, 649, 149, 170, 286, 830], [926, 588, 328, 602, 898, 122], [46, 625, 796, 886, 126, 277], [551, 820, 960, 968, 834, 63], [683, 462, 291, 525, 190, 567], [822, 23, 399, 200, 162, 129], [859, 384, 165, 63, 839, 839], [952, 641, 64, 917, 982, 597], [878, 912, 1006, 883, 194, 356], [0, 0, 0, 0, 0, 0]]
private def carry : List ZP := [[-693, -1302, -990, -1263, 118946, 153261], [-639873627, 1143989052, -1634913961, 2761631712, 6393503767, -7708897239], [13933534795, -19073261713, -24802668532, 3458262753, -48688459570, 4745060452], [172948069, 7119758133, 37442921543, 99744454275, 165191340470, 194854940413], [289656376710, 335058573066, 396677291816, 540086426531, 708840053011, 797106798776], [1117756910240, 1120427500956, 1398981791655, 1656774279128, 1847058291871, 2052424496840], [2209455003334, 2407571949827, 2550573176997, 2786253696428, 3083814797429, 3283799815104], [3431676005940, 3679855752946, 3579256841280, 4095597650306, 3873249026628, 4174809986528], [4009921914129, 4168908658783, 4066775626995, 4232664423433, 4149731320700, 4316421683473], [3961206104742, 4117085709563, 3698025900350, 3808294975907, 3477605644670, 3324494821649], [3104232199470, 2859620945457, 2657869980674, 2505967137775, 2241997031058, 2096476836659], [1765866129030, 1562568209607, 1338295830087, 1102349957018, 973349057527, 749808908473], [643717927900, 483988693637, 391600699072, 322289418649, 245673810611, 181241829205], [128924571821, 56599274350, 38128713092, 0, 0, 0], [0, 0, 0]]

private theorem checked_terminal :
    checkedModBlocks (2^62) 1031 (centerZeroRearZWith centerZeroRearNumeratorResidue centerZeroRearBERemainder centerZeroRearPrincipalRemainder)
      complementBlocks centerZeroRow2ZRemainderBlocks quotient carry=true := by
  decide

theorem actual_center_zero_row2_Z_remainder {R : Type*} [CommRing R]
    (f : PointField→+*R) (g : R) (root : eval monicComplement g=0) :
    let p:=archiveRawReducedDeck g (559:R) 0
    let d:=-g*verticalRest (0:Fin 3) (0:R)*archiveRawNormalizedR g (559:R) 0 2
    VerticalCenter2Suffix.ordinaryZ 0 g 0 p d 2=eval centerZeroRow2ZRemainder g := by
  have join : Packing.read g (centerZeroRearZWith centerZeroRearNumeratorResidue centerZeroRearBERemainder centerZeroRearPrincipalRemainder)=eval centerZeroRow2ZRemainder g :=
    read_mod_blocks g root (prime_int_zero f) checked_terminal
  have cut := read_center_zero_row2_Z_from_cuts g centerZeroRearNumeratorResidue centerZeroRearBERemainder centerZeroRearPrincipalRemainder
      (center_zero_rear_numerator_read f g) (center_zero_rear_BE_remainder f g root)
      (center_zero_rear_principal_remainder f g root)
  exact (actual_center_zero_ordinary_AZ_exprs f g root 2).2.trans (cut.trans join)

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter0Sparse
