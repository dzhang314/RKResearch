module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter0DeckExpr
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter0H0Data

@[expose] public section

/-! The single cross suffix product in the actual center-zero deck,
at a root of the literal monic h0. An integer carry proves the read;
no other suffix product, row, or determinant is computed. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter0Sparse
open NormalizedTable VerticalCenter0Record VerticalCenter2Coefficients
open IntegerPolyRootReplay

def centerZeroCrossRemainderBlocks : List ZP := [[360, 624, 578, 25, 1007, 205], [910, 195, 135, 773, 786, 891], [661, 435, 457, 867, 979, 600], [872, 871, 733, 838, 661, 1028], [400, 353, 545]]
def centerZeroCrossRemainder : ZP := centerZeroCrossRemainderBlocks.flatten
private def quotient : List ZP := [[405, 467, 35, 104, 865, 835], [786, 610, 843, 95, 116, 866], [936, 40, 820, 266, 76, 547], [420, 719, 124, 607, 262, 0], [0, 0, 0, 0]]
private def carry : List ZP := [[-315, -726, -579, -622, 513570532, -10689904564484441535389753], [-42180460369442777185193657, -84141093219062051124123066, -145455386819000745589690694, -243756177303235473076543411, -386043735781712581739064786, -574049360621348933082601877], [-814748467217380380651379685, -1102977193806145300783597555, -1428643832082088457422080971, -1816704376099608881743230827, -2247494111686817488430393291, -2739336393155885319683261194], [-3251079794172604290225715054, -3794892738669989454003551344, -4378672002694371635642926143, -4974252630739375337657469600, -5569349331364950794326831721, -6143556053780845527546593799], [-6706372288989494647534261906, -7180040471230868733423565016, -7585015144384652692583274515, -7880306910787247150785570113, -8071747746075469520504813686, -8100814894572938850064644355], [-8061277235656323125451314419, -7868633986981905214371372238, -7619581444847958435231405230, -7199589708921192024711288487, -6747318035101729765936001664, -6219984084538950860040641908], [-5674376097438437483380009949, -5062199402692268416669961717, -4452396287724899863311121290, -3800808091529187840873446327, -3181339988371891526657816552, -2564368663655791697305673441], [-2011286966538406061526118824, -1500847658160944612963885414, -1072375104434043891553087879, -720959975847047900396478407, -450965584372237535134801735, -249800122770068520030016840], [-112545913863567582340877139, -37040358920608537345145966, -6934752183100301893909524, 0, 0, 0], [0]]

private theorem checked_s1 :
    checkedModBlocks (2^109) 1031 (centerZeroSuffixProducts 1)
      complementBlocks centerZeroCrossRemainderBlocks quotient carry=true := by
  decide

theorem actual_center_zero_cross_suffix_remainder {R : Type*} [CommRing R]
    (f : PointField→+*R) (g : R) (root : eval monicComplement g=0) :
    let p:=archiveRawReducedDeck g (559:R) 0
    (p 3).z*(p 4).x+(p 3).x*(p 4).z=eval centerZeroCrossRemainder g := by
  have read : Packing.read g (centerZeroSuffixProducts 1)=eval centerZeroCrossRemainder g :=
    read_mod_blocks g root (prime_int_zero f) checked_s1
  exact (actual_center_zero_suffix_product_exprs f g).2.1.trans read

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter0Sparse
