module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter0RearNumeratorResidue
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter0RearBEResidue

@[expose] public section

/-! One actual ordinary rear row entry in the literal center-zero
section, using checked N and BE cuts.
No other row, minor or chart is checked. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter0Sparse
open NormalizedTable VerticalCenter0Record
open VerticalCenter2Coefficients (checkedModBlocks read_mod_blocks prime_int_zero)
open IntegerPolyRootReplay

def centerZeroRow2ARemainderBlocks : List ZP := [[1014, 979, 357, 426, 536, 146], [438, 36, 189, 456, 509, 653], [939, 175, 331, 442, 386, 869], [484, 469, 328, 741, 620, 1028], [130, 410, 611]]
def centerZeroRow2ARemainder : ZP := centerZeroRow2ARemainderBlocks.flatten
private def quotient : List ZP := [[883, 912, 301, 128, 64, 510], [679, 287, 225, 362, 432, 976], [759, 773, 312, 620, 611, 132], [875, 322, 184, 850, 452, 643], [603, 481, 54, 617, 74, 783], [631, 780, 550, 695, 846, 880], [332, 885, 383, 44, 812, 317], [433, 285, 273, 415, 621, 300], [577, 1007, 842, 351, 68, 176], [0, 0, 0, 0, 0, 0]]
private def carry : List ZP := [[-687, -1500, -1341, -1446, -1741, -1843], [-1754, -2056, -2020, -124864145235, -218933338858, -594475610822], [-718648945216, -227832257365, 1666152346833, 5000518115799, 10570218638432, 18187248125131], [26350636970747, 40087455994412, 56272844129388, 76648687159167, 98732286786168, 126485563383764], [151069927654296, 186737568670318, 226112845510847, 271565559730540, 314041374724145, 364993940556457], [415462438675679, 462400035282605, 518059873816990, 573020431623111, 618049382988967, 660624396157838], [697369443769134, 735472283777719, 772435072891174, 805842856908407, 835823975150146, 853270454400628], [872469088933022, 878450776178492, 884394292061703, 885820426290083, 875382846689778, 859554786941876], [840469757483383, 821536710758251, 815857408541612, 789067139181596, 767482177506571, 741460465602783], [706351432346397, 662910662176398, 637538504946252, 596719587521758, 555979094999689, 515148446881266], [479863580885066, 429120373985854, 397770681955719, 360843720296938, 323491659366570, 285390483369711], [255722455118220, 213919794410353, 179838262847174, 146197801523202, 118388183968900, 93343222471587], [77429712656390, 62883704709745, 52256238762743, 40077993658179, 28272238418224, 16823023731343], [8894532394243, 3371259845812, 806451106352, 0, 0, 0], [0, 0, 0]]

private theorem checked_terminal :
    checkedModBlocks (2^68) 1031 (centerZeroRearAWith centerZeroRearNumeratorResidue centerZeroRearBERemainder)
      complementBlocks centerZeroRow2ARemainderBlocks quotient carry=true := by
  decide

theorem actual_center_zero_row2_A_remainder {R : Type*} [CommRing R]
    (f : PointField→+*R) (g : R) (root : eval monicComplement g=0) :
    let p:=archiveRawReducedDeck g (559:R) 0
    let d:=-g*verticalRest (0:Fin 3) (0:R)*archiveRawNormalizedR g (559:R) 0 2
    VerticalCenter2Suffix.ordinaryA 0 g 0 (archiveCleanForwardNumerator (559:R)) p d 2=eval centerZeroRow2ARemainder g := by
  have join : Packing.read g (centerZeroRearAWith centerZeroRearNumeratorResidue centerZeroRearBERemainder)=eval centerZeroRow2ARemainder g :=
    read_mod_blocks g root (prime_int_zero f) checked_terminal
  have cut := read_center_zero_row2_A_from_cuts g centerZeroRearNumeratorResidue centerZeroRearBERemainder
      (center_zero_rear_numerator_read f g) (center_zero_rear_BE_remainder f g root)
  exact (actual_center_zero_ordinary_AZ_exprs f g root 2).1.trans (cut.trans join)

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter0Sparse
