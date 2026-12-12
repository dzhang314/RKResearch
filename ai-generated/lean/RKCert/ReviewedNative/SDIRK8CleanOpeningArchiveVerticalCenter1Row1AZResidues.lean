module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1PaidOrdinaryRead
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter2SuffixPilot

@[expose] public section

/-! One actual ordinary row at center one. Each integral carry has
its own small reflected check at the same original monic root. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter1Sparse
open NormalizedTable IntegerPolyRootReplay IntegerPolyRootReplay.Packing
open VerticalCenter1Record (monicComplement)
open VerticalCenter2Coefficients (checkedModBlocks read_mod_blocks prime_int_zero)
open VerticalCenter2Suffix (ordinaryA ordinaryZ)

local infixl:65 " ⊞ " => Packing.Expr.plus
local infixl:65 " ⊟ " => Packing.Expr.minus
local infixl:70 " ⊠ " => Packing.Expr.times

private def h1Blocks : List ZP :=
  [monicComplement.take 6,(monicComplement.drop 6).take 6,(monicComplement.drop 12).take 6,
    (monicComplement.drop 18).take 6,(monicComplement.drop 24).take 6,(monicComplement.drop 30).take 6]

private theorem h1_blocks_exact : h1Blocks.flatten=monicComplement := by
  decide

private structure Row1Gate where
  radix : ℕ
  remBlocks : List ZP
  qBlocks : List ZP
  carryBlocks : List ZP

private def gateCheck (e : Expr) (C : Row1Gate) : Bool :=
  checkedModBlocks C.radix 1031 e h1Blocks C.remBlocks C.qBlocks C.carryBlocks

private theorem gateRead {R : Type*} [CommRing R] (f : PointField→+*R) (g : R)
    (root : eval monicComplement g=0) (e : Expr) (C : Row1Gate)
    (ok : gateCheck e C=true) :
    Packing.read g e=eval C.remBlocks.flatten g := by
  have hh : eval h1Blocks.flatten g=0 := by rw [h1_blocks_exact,root]
  exact read_mod_blocks g hh (prime_int_zero f) ok

private def hopGate : Row1Gate :=
  ⟨18446744073709551616,[[290, 846, 192, 300, 69, 414], [504, 568, 399, 628, 961, 513], [714, 400, 17, 826, 681, 276], [964, 740, 623, 268, 524, 216], [103, 304, 873, 183, 105, 380], [533, 519, 408]],[[110, 45, 20, 204, 500, 823], [804, 911, 268, 254, 152, 600], [1013, 234, 232, 1019, 238, 513], [352, 328, 603, 569, 1008, 720], [82, 940]],[[-50, -76, -112, -189, -450, -899], [-175531, 28998205, 41514869642, -2936208934786, 7217276504096, -3724756409439], [9295510537521, -3103813425140, 8122380028823, 9799841267515, 5478928475569, 7524201786126], [14122075035789, 2449917788950, 16273888424587, 13784633515221, 16543676105229, 21340281974188], [7098881394701, 24668230153625, 18124186964069, 25856645936946, 16394528130150, 16269759279736], [24929429339533, 14145448471886, 26520149169040, 14940245996112, 26605579407246, 22627773685405], [15134004770661, 21739282759147, 21601787472147, 17241175920243, 28461215448574, 14592687612951], [15451646538207, 17741150651507, 8987143652694, 20459238986913, 15511047862324, 12823579001882], [7061701284521, 12128198110062, 18096594106947, 17093877474348, 17850818296664, 4020953409804], [7917016323999, 12058624398474, 7392265701970, 7524316461558, 1122943464460]]⟩

private def headGate : Row1Gate :=
  ⟨9223372036854775808,[[471, 621, 39, 872, 199, 384], [760, 12, 175, 288, 307, 477], [96, 574, 4, 518, 545, 727], [303, 571, 972, 404, 963, 236], [945, 15, 330, 593, 756, 478], [384, 807, 481]],[[72, 479, 238, 41, 765, 970], [452, 319, 1010, 65, 260, 969], [174, 248, 292, 375, 667, 1010], [24, 520, 503, 632, 107, 878], [91]],[[-33, -253, -399, -523, -830, -1394], [-1044893, 153378400, 513559834665, -7243036183434, 381212979647, -9980306273572], [-1247100720033, -12659818866228, -13368767075035, -10115208555186, -13759306617499, -17873240089331], [-10678781664073, -23901052136204, -22783037539580, -25933644106643, -28042838351919, -18564039710912], [-35090109696778, -29697471307366, -34827422722001, -25878544100288, -27672673018171, -33724367030007], [-26168370010354, -35711854112556, -27405502407689, -37301698138200, -31275249303035, -26323846034428], [-32431072713230, -31560384845089, -28982411829903, -36100705815857, -22416306641333, -23713085205418], [-23916722542104, -18176370293279, -27550432394699, -21632183388792, -17667248542839, -14345541347387], [-20935664463897, -26058382315786, -24081858011886, -20662705706345, -8478862007846, -12888935688411], [-15319497229894, -9898016818558, -7871498686637, -1122943464461]]⟩

private def shiftGate : Row1Gate :=
  ⟨18446744073709551616,[[846, 451, 471, 311, 813, 223], [655, 614, 781, 11, 986, 745], [339, 817, 864, 775, 476, 961], [349, 2, 201, 631, 806, 191], [136, 380, 713, 1019, 337, 226], [900, 137, 938]],[[392, 268, 997, 913, 181, 1009], [80, 137, 802, 987, 748, 997], [459, 716, 576, 149, 1019, 504], [955, 489, 470, 367, 176, 336], [526, 415, 506]],[[-178, -317, -871, -1297, -1702, 21507], [-3896528, 12176490378, 608998203692, 33905873880, 3047159172992, -14420143534286], [3236000374889, -19486489972815, 915528234481, -23179236345112, -25610866734136, -17880650876845], [-26080167082998, -31374558840791, -18322273231921, -43665137933029, -45501992559529, -46797184558296], [-55163916650234, -30166307558920, -73351683255385, -52882913454234, -70493721046348, -47972877766260], [-51391342423034, -66020099851343, -50951371722340, -69603697670212, -55042868597392, -74223083093936], [-58922412979854, -54818425516551, -60024979447881, -61836988201655, -55323742394324, -76575575582078], [-43554520433498, -49109136767231, -44627805634628, -35676324371684, -55730673610118, -44739832898116], [-31735203690534, -28164256218337, -38182615189440, -51756505807466, -49708286043571, -39899072588553], [-17591613666132, -24206942661557, -33310754142587, -20943136350107, -17579583881539, -2655639475126]]⟩

private def beamGate : Row1Gate :=
  ⟨17592186044416,[[229, 287, 711, 33, 773, 391], [1004, 982, 851, 734, 824, 11], [471, 344, 829, 491, 485, 1012], [635, 707, 441, 189, 739, 393], [890, 880, 618, 210, 59, 1005], [691, 925, 451]],[[869, 521, 471, 1017, 643, 104], [187, 969, 817, 59, 774, 476], [215, 785, 880, 269, 527, 865], [922, 170, 663, 700, 733, 642], [693, 959]],[[-393, -669, -1108, -1499, -3082, -4882171], [-31035468, -40694437, -43227070, -61284984, -59361793, -79572091], [-87466526, -85663486, -101139611, -104632065, -130745811, -150123409], [-164360683, -156991551, -150106968, -181696105, -199034095, -203874321], [-229821929, -221324700, -217563082, -244465221, -251079774, -222992982], [-217370188, -218896421, -236632575, -227302662, -221217105, -209133680], [-236987905, -201015586, -225286404, -191238792, -172556295, -158378052], [-156624372, -150530870, -131882429, -103748485, -102575837, -98295714], [-107815699, -87653657, -66918528, -51256262, -55846703, -65529331], [-37380315, -32567787, -13886450, -9322046, -3232069]]⟩

def centerOneRow1AResidueBlocks : List ZP := [[553, 159, 718, 181, 869, 382], [263, 524, 437, 38, 502, 458], [624, 677, 174, 970, 588, 406], [378, 176, 208, 975, 652, 223], [944, 351, 965, 748, 4, 140], [873, 345, 237]]
def centerOneRow1AResidue : ZP := centerOneRow1AResidueBlocks.flatten
private def aGate : Row1Gate :=
  ⟨144115188075855872,centerOneRow1AResidueBlocks,[[32, 1002, 523]],[[-15, -469, -760, -690454660914, -865329640167, -2143726041204], [-99497834261, -2330661363502, -1178898568412, -3027146195438, -2960814306286, -2565838060288], [-2213073015727, -2484430742313, -33165945439, -1420105436929, -1037189534075, -2499506171903], [-1480407153952, -1462316638685, -3051266881919, -1914579516518, -2131665697806, -1329652861334], [-569851226907, -2228148444957, -1184928740288, -2683426408123, -2653275549319, -1863323056695], [-633168029987, -177890066099, -3030161280769, -2083424323334, -2788954412344, -1359803718854]]⟩

def centerOneRow1DResidueBlocks : List ZP := [[101, 410, 418, 668, 276, 243], [676, 90, 162, 462, 363, 522], [486, 812, 59, 176, 963, 396], [515, 144, 741, 354, 562, 575], [758, 763, 437, 101, 406, 260], [754, 598, 348]]
def centerOneRow1DResidue : ZP := centerOneRow1DResidueBlocks.flatten
private def dGate : Row1Gate :=
  ⟨2305843009213693952,centerOneRow1DResidueBlocks,[[856, 186, 835, 46, 201, 668], [868, 756, 799, 59, 108, 904], [199, 346, 89, 328, 155, 507], [442, 838, 981, 976, 740, 121], [674]],[[-387, -511, -1344, -1302, -2253, -528], [-3851014, 4306023105, -1600097094545, -4995680827564, -2836102459047, -5390213405545], [-4797474820256, -7195243488835, -7021598030485, -9287439070132, -7653029311714, -11298422777025], [-13029622143314, -15462333609347, -18402841242139, -17919285921743, -13626217021286, -19054450567498], [-21295270467518, -19699459293547, -25919981967672, -21506244612082, -24027336747533, -24367772843727], [-27392645489569, -22709222217162, -22060075144898, -21305716942775, -25258060482260, -22203394657298], [-20650860385072, -19933185577014, -23504968358042, -19702205542568, -21455646881187, -18699519895376], [-17235299327976, -16315100187076, -14531047999141, -13748641414412, -10169173444651, -7220964490810], [-7611515061795, -10363275512532, -9388289506413, -8416751178051, -4822258007590, -4133949571220], [-5197191567783, -5004022807663, -2913565608193, -1652327721934]]⟩


private def hopShort : Expr := .atom hopGate.remBlocks.flatten
private def headShort : Expr := .atom headGate.remBlocks.flatten
private def shiftShort : Expr := .atom shiftGate.remBlocks.flatten
private def beamShort : Expr := .atom beamGate.remBlocks.flatten
private def row1P := centerOnePaidOrdinaryPairs 1
private def row1Q := centerOneOrdinaryQExpr row1P
private def row1Y := centerOneOrdinaryYExpr row1P
private def row1N := centerOnePaidNodalOfWords 1 hopShort headShort shiftShort
private def row1BEExpr := centerOneBEExpr row1Q row1Y row1N

private def row1AExpr : Expr :=
  centerOneForwardExpr row1P.x row1Q ⊠ beamShort

private def row1DTail : Expr :=
  .coeff 4 (row1Y ⊟ row1Q) ⊠ (row1Y ⊟ .coeff 2 row1Q) ⊠
    (row1Y ⊟ .coeff 3 row1Q) ⊠ row1N.main

private def row1DExpr : Expr :=
  row1Q ⊠ row1Y ⊠ beamShort ⊞ row1DTail

private theorem hop_check : gateCheck (centerOnePaidWordExpr centerOneTerminalHop 1) hopGate=true := by
  decide
private theorem head_check : gateCheck (centerOnePaidWordExpr centerOneTerminalHead 1) headGate=true := by
  decide
private theorem shift_check : gateCheck (centerOnePaidWordExpr centerOneTerminalShift 1) shiftGate=true := by
  decide
private theorem beam_check : gateCheck row1BEExpr beamGate=true := by
  decide
private theorem a_check : gateCheck row1AExpr aGate=true := by
  decide
private theorem d_check : gateCheck row1DExpr dGate=true := by
  decide

private theorem actual_row1_short_words {R : Type*} [CommRing R]
    (f : PointField→+*R) (g : R) (root : eval monicComplement g=0) :
    CenterOnePaidWordReads g 1 hopShort headShort shiftShort := by
  obtain ⟨h,e,j⟩:=actual_center_one_paid_word_reads f g root 1
  exact ⟨h.trans (gateRead f g root _ hopGate hop_check),e.trans (gateRead f g root _ headGate head_check),
    j.trans (gateRead f g root _ shiftGate shift_check)⟩

theorem actual_center_one_row1_ordinary_AZ_residues {R : Type*} [CommRing R]
    (f : PointField→+*R) (g : R) (root : eval monicComplement g=0) :
    let p:=archiveRawReducedDeck g (559:R) (1:R)
    let d:=-g*verticalRest (1:Fin 3) (1:R)*archiveRawNormalizedR g (559:R) (1:R) 2
    ordinaryA 1 g (1:R) (archiveCleanForwardNumerator (559:R)) p d 1=eval centerOneRow1AResidue g ∧
      2*ordinaryZ 1 g (1:R) p d 1=eval centerOneRow1DResidue g := by
  have words:=actual_row1_short_words f g root
  have az:=actual_center_one_paid_AZ_of_word_reads f g 1 hopShort headShort shiftShort words
  have beam : Packing.read g row1BEExpr=Packing.read g beamShort :=
    gateRead f g root row1BEExpr beamGate beam_check
  have ha : Packing.read g (centerOneOrdinaryAExpr row1P row1N)=Packing.read g row1AExpr := by
    change Packing.read g (centerOneForwardExpr row1P.x row1Q)*Packing.read g row1BEExpr=
      Packing.read g (centerOneForwardExpr row1P.x row1Q)*Packing.read g beamShort
    rw [beam]
  have hz : Packing.read g (centerOneOrdinaryDoubleZExpr row1P row1N)=Packing.read g row1DExpr := by
    change Packing.read g row1Q*Packing.read g row1Y*Packing.read g row1BEExpr+Packing.read g row1DTail=
      Packing.read g row1Q*Packing.read g row1Y*Packing.read g beamShort+Packing.read g row1DTail
    rw [beam]
  exact ⟨az.1.trans (ha.trans (gateRead f g root row1AExpr aGate a_check)),
    az.2.trans (hz.trans (gateRead f g root row1DExpr dGate d_check))⟩

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter1Sparse
