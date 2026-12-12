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

private structure Row0Gate where
  radix : ℕ
  remBlocks : List ZP
  qBlocks : List ZP
  carryBlocks : List ZP

private def gateCheck (e : Expr) (C : Row0Gate) : Bool :=
  checkedModBlocks C.radix 1031 e h1Blocks C.remBlocks C.qBlocks C.carryBlocks

private theorem gateRead {R : Type*} [CommRing R] (f : PointField→+*R) (g : R)
    (root : eval monicComplement g=0) (e : Expr) (C : Row0Gate)
    (ok : gateCheck e C=true) :
    Packing.read g e=eval C.remBlocks.flatten g := by
  have hh : eval h1Blocks.flatten g=0 := by rw [h1_blocks_exact,root]
  exact read_mod_blocks g hh (prime_int_zero f) ok

private def hopGate : Row0Gate :=
  ⟨36893488147419103232,[[691, 998, 517, 281, 1027, 842], [334, 1007, 639, 329, 114, 294], [1002, 55, 684, 53, 258, 272], [893, 436, 701, 163, 240, 176], [402, 972, 549, 1025, 976, 423], [161, 694, 682]],[[191, 181, 57, 418, 460, 641], [836, 874, 903, 983, 927, 176], [744, 22, 482, 142, 765, 433], [161, 383, 438, 939, 540, 713], [856, 295]],[[-87, -178, -256, -443, -696, -1139], [-175676, 195537321, 81130966314, -5862770360997, 14419461997908, -7437048971828], [18572401685090, -6196915180538, 16236525036346, 19585525979516, 10953561503198, 15043153721860], [28221207814070, 4905459427432, 32528510183137, 27554764146049, 33071845762207, 42646495423580], [14202643686691, 49303169779325, 36233234222593, 51677357832141, 32770486027443, 32526193836548], [49824491137574, 28282529533013, 53003638278258, 29871433137618, 53177464744096, 45226682575253], [30254409645533, 43453826467825, 43175844768534, 34470898121310, 56880924665904, 29170345304702], [30886331337301, 35457012805842, 17971428540554, 40892751724242, 31002062902687, 25629646052052], [14118407416015, 24246285054957, 36172436473564, 34167945253154, 35673040619426, 8039543885272], [15828028572605, 24100545878962, 14776256965242, 15035960596929, 2243881672735]]⟩

private def headGate : Row0Gate :=
  ⟨18446744073709551616,[[324, 347, 849, 733, 665, 724], [540, 371, 600, 424, 861, 1009], [113, 590, 309, 737, 334, 248], [673, 869, 1016, 54, 332, 26], [606, 756, 749, 389, 229, 46], [894, 343, 143]],[[194, 199, 994, 526, 834, 436], [505, 59, 542, 779, 738, 728], [921, 700, 712, 294, 200, 639], [831, 511, 332, 408, 441, 915], [736]],[[-88, -187, -691, -974, -1614, -1785], [-1045335, 1069529065, 1021929470999, -14472372363732, 755875559284, -19942578379953], [-2499036606317, -25304689406711, -26718975821515, -20220360190618, -27503679034733, -35720237360701], [-21351774253246, -47772856231282, -45539553725481, -51837497076736, -56044816361641, -37116617949780], [-70133359645094, -59362745231074, -69606815229623, -51726410290656, -55315407072582, -67403822085575], [-52310820509231, -71376039264981, -54784133969859, -74554417955802, -62510759886782, -52618618375193], [-64822387550633, -63080591965374, -57935573097396, -72149682033644, -44806973288594, -47397014761938], [-47801135173359, -36336644466830, -55064955464740, -43235415694478, -35311261634115, -28676830259149], [-41849007899981, -52084784766391, -48132636779168, -41293609169747, -16949674375385, -25764443230234], [-30617661349244, -19783457371042, -15729705078709, -2243881672736]]⟩

private def shiftGate : Row0Gate :=
  ⟨36893488147419103232,[[96, 51, 837, 909, 350, 540], [867, 660, 890, 707, 549, 126], [540, 885, 189, 748, 747, 61], [413, 865, 415, 51, 400, 589], [120, 868, 102, 548, 787, 629], [836, 815, 689]],[[783, 196, 831, 840, 94, 707], [727, 773, 66, 909, 984, 560], [98, 398, 621, 761, 708, 239], [331, 75, 577, 836, 681, 749], [1014, 318, 433]],[[-354, -479, -1046, -1320, -1774, 21580], [-26945950, 24543734266, 1216897523802, 71030987275, 6075728816757, -28811084618908], [6447597214159, -38935720138378, 1808937423876, -46341265550436, -51191319073382, -35754427890428], [-52140634412486, -62710148581522, -36650532809213, -87295476335798, -90964060159778, -93563133578457], [-110254295101312, -60350388667279, -146617324970491, -105739216106732, -140904229127354, -95906832167099], [-102751919071446, -131971090249983, -101876207317385, -139135573289208, -110057515997265, -148366918846256], [-117794194583614, -109592375503131, -119999643266066, -123613439891788, -110623989433902, -153054452450759], [-87079909135840, -98170073034979, -89209478271858, -71341033698446, -111405802363457, -89428114057214], [-63441273160392, -56311572164379, -76343943613677, -103467984515513, -99363872549541, -79744332045128], [-35172890707726, -48402869197003, -66581734805598, -41866182666289, -35130507718675, -5306536736903]]⟩

private def beamGate : Row0Gate :=
  ⟨8796093022208,[[1, 748, 102, 958, 229, 664], [990, 92, 897, 400, 49, 132], [233, 173, 334, 879, 741, 865], [130, 337, 386, 995, 197, 623], [25, 342, 842, 641, 927, 380], [264, 556, 484]],[[427, 23, 61, 145, 910, 500], [591, 998, 979, 642, 928, 872], [393, 864, 968, 829, 983, 388], [3, 488, 756, 760, 373, 1019], [814, 719]],[[-193, -224, -351, -322, -10662, -1695146], [-13592887, -22230550, -31601117, -36125568, -52214145, -55700586], [-58217834, -71281909, -75017390, -72523706, -83333137, -85111762], [-97506333, -91426109, -91932716, -98696292, -108467390, -107211896], [-127880470, -125702364, -123586351, -105074796, -118561073, -107152520], [-117432118, -108584433, -100754546, -108808740, -113962637, -120005333], [-115866327, -119258162, -101125880, -97802668, -90115729, -97801685], [-81651216, -76818187, -72570625, -65926752, -64801135, -51378802], [-66922516, -57949506, -49444945, -36072359, -32000153, -26727720], [-21851047, -15645645, -5130226, -1743757, -481729]]⟩

def centerOneRow0AResidueBlocks : List ZP := [[527, 580, 958, 588, 163, 94], [27, 127, 24, 66, 659, 594], [848, 441, 791, 504, 910, 390], [230, 933, 530, 113, 453, 916], [254, 747, 857, 774, 6, 1014], [988, 34, 667]]
def centerOneRow0AResidue : ZP := centerOneRow0AResidueBlocks.flatten
private def aGate : Row0Gate :=
  ⟨18014398509481984,centerOneRow0AResidueBlocks,[[271, 368, 90]],[[-123, -302, -423, -376629775, -281718738230, -38416192051], [-360810897171, -86248116515, -250081874552, -372863035605, -34649898578, -337836508214], [-150651731890, -18454837591, -49715071868, -87754634112, -65156874465, -125794196294], [-331057180267, -279082332809, -325784369609, -48961813225, -126924084203, -145378921311], [-374746182406, -74195978142, -234640072032, -9415733429, -128807230616, -317121895145], [-241419400117, -349135387867, -143119144994, -99430142803, -209405906698, -182288595030]]⟩

def centerOneRow0DResidueBlocks : List ZP := [[441, 172, 839, 391, 32, 981], [579, 929, 671, 594, 905, 801], [118, 940, 670, 906, 900, 530], [580, 680, 355, 43, 633, 695], [532, 975, 702, 730, 482, 765], [696, 440, 614]]
def centerOneRow0DResidue : ZP := centerOneRow0DResidueBlocks.flatten
private def dGate : Row0Gate :=
  ⟨288230376151711744,centerOneRow0DResidueBlocks,[[665, 202, 188, 849, 897, 6], [162, 449, 204, 174, 492, 436], [770, 390, 893, 834, 378, 858], [277, 396, 661, 424, 189, 1002], [274]],[[-301, -423, -672, -1356, -1637, 384], [-4598587, 2578463881, -480231525161, -784564766540, -761605135957, -911185338261], [-1629760555370, -1571110791111, -1517592224413, -2101794280382, -1920730058760, -1749157547720], [-1892662164316, -2289250149234, -2779192511057, -2091854776652, -2431214818229, -2544534676062], [-3018338100213, -2860052040754, -3389925863295, -2812054923293, -3108125256992, -2343616651288], [-3092587144052, -2422423319959, -2939040951886, -2295836024030, -2280457255440, -2657172042760], [-2989122679888, -3325228624535, -2751982578830, -3227966951486, -2600072881398, -2482618313762], [-2301026814579, -2709628492677, -2147817644638, -2246926664982, -1852440223746, -1830478280454], [-1753019954654, -1495718101843, -2013528376230, -1783778743057, -1385193901438, -799805667736], [-704534717241, -636589600087, -524191059424, -348025831982]]⟩


private def hopShort : Expr := .atom hopGate.remBlocks.flatten
private def headShort : Expr := .atom headGate.remBlocks.flatten
private def shiftShort : Expr := .atom shiftGate.remBlocks.flatten
private def beamShort : Expr := .atom beamGate.remBlocks.flatten
private def row0P := centerOnePaidOrdinaryPairs 0
private def row0Q := centerOneOrdinaryQExpr row0P
private def row0Y := centerOneOrdinaryYExpr row0P
private def row0N := centerOnePaidNodalOfWords 0 hopShort headShort shiftShort
private def row0BEExpr := centerOneBEExpr row0Q row0Y row0N

private def row0AExpr : Expr :=
  centerOneForwardExpr row0P.x row0Q ⊠ beamShort

private def row0DTail : Expr :=
  .coeff 4 (row0Y ⊟ row0Q) ⊠ (row0Y ⊟ .coeff 2 row0Q) ⊠
    (row0Y ⊟ .coeff 3 row0Q) ⊠ row0N.main

private def row0DExpr : Expr :=
  row0Q ⊠ row0Y ⊠ beamShort ⊞ row0DTail

private theorem hop_check : gateCheck (centerOnePaidWordExpr centerOneTerminalHop 0) hopGate=true := by
  decide
private theorem head_check : gateCheck (centerOnePaidWordExpr centerOneTerminalHead 0) headGate=true := by
  decide
private theorem shift_check : gateCheck (centerOnePaidWordExpr centerOneTerminalShift 0) shiftGate=true := by
  decide
private theorem beam_check : gateCheck row0BEExpr beamGate=true := by
  decide
private theorem a_check : gateCheck row0AExpr aGate=true := by
  decide
private theorem d_check : gateCheck row0DExpr dGate=true := by
  decide

private theorem actual_row0_short_words {R : Type*} [CommRing R]
    (f : PointField→+*R) (g : R) (root : eval monicComplement g=0) :
    CenterOnePaidWordReads g 0 hopShort headShort shiftShort := by
  obtain ⟨h,e,j⟩:=actual_center_one_paid_word_reads f g root 0
  exact ⟨h.trans (gateRead f g root _ hopGate hop_check),e.trans (gateRead f g root _ headGate head_check),
    j.trans (gateRead f g root _ shiftGate shift_check)⟩

theorem actual_center_one_row0_ordinary_AZ_residues {R : Type*} [CommRing R]
    (f : PointField→+*R) (g : R) (root : eval monicComplement g=0) :
    let p:=archiveRawReducedDeck g (559:R) (1:R)
    let d:=-g*verticalRest (1:Fin 3) (1:R)*archiveRawNormalizedR g (559:R) (1:R) 2
    ordinaryA 1 g (1:R) (archiveCleanForwardNumerator (559:R)) p d 0=eval centerOneRow0AResidue g ∧
      2*ordinaryZ 1 g (1:R) p d 0=eval centerOneRow0DResidue g := by
  have words:=actual_row0_short_words f g root
  have az:=actual_center_one_paid_AZ_of_word_reads f g 0 hopShort headShort shiftShort words
  have beam : Packing.read g row0BEExpr=Packing.read g beamShort :=
    gateRead f g root row0BEExpr beamGate beam_check
  have ha : Packing.read g (centerOneOrdinaryAExpr row0P row0N)=Packing.read g row0AExpr := by
    change Packing.read g (centerOneForwardExpr row0P.x row0Q)*Packing.read g row0BEExpr=
      Packing.read g (centerOneForwardExpr row0P.x row0Q)*Packing.read g beamShort
    rw [beam]
  have hz : Packing.read g (centerOneOrdinaryDoubleZExpr row0P row0N)=Packing.read g row0DExpr := by
    change Packing.read g row0Q*Packing.read g row0Y*Packing.read g row0BEExpr+Packing.read g row0DTail=
      Packing.read g row0Q*Packing.read g row0Y*Packing.read g beamShort+Packing.read g row0DTail
    rw [beam]
  exact ⟨az.1.trans (ha.trans (gateRead f g root row0AExpr aGate a_check)),
    az.2.trans (hz.trans (gateRead f g root row0DExpr dGate d_check))⟩

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter1Sparse
