module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1PaidOrdinaryRead
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter2SuffixPilot
import Mathlib.Tactic.Ring

@[expose] public section

/-! The third actual ordinary row at center one. The exact M/T
combinations avoid three independent intermediate word carries.
Every certificate uses the same original monic root. -/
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

private structure Row2Gate where
  radix : ℕ
  remBlocks : List ZP
  qBlocks : List ZP
  carryBlocks : List ZP

private def gateCheck (e : Expr) (C : Row2Gate) : Bool :=
  checkedModBlocks C.radix 1031 e h1Blocks C.remBlocks C.qBlocks C.carryBlocks

private theorem gateRead {R : Type*} [CommRing R] (f : PointField→+*R) (g : R)
    (root : eval monicComplement g=0) (e : Expr) (C : Row2Gate)
    (ok : gateCheck e C=true) :
    Packing.read g e=eval C.remBlocks.flatten g := by
  have hh : eval h1Blocks.flatten g=0 := by rw [h1_blocks_exact,root]
  exact read_mod_blocks g hh (prime_int_zero f) ok

private def mGate : Row2Gate :=
  ⟨18446744073709551616,[[757, 550, 455, 768, 357, 834], [405, 846, 127, 359, 669, 1014], [165, 604, 567, 224, 983, 590], [185, 272, 207, 64, 778, 517], [552, 557, 44, 615, 269, 506], [316, 179, 945]],[[536, 828, 775, 1028, 902, 216], [293, 727, 527, 637, 283, 76], [698, 683, 165, 882, 207, 931], [768, 875, 5, 446, 10, 907], [237, 240]],[[-243, -642, -1155, -1718, -2308, -2729], [-176950, 502110821, -106213118750, 6991864276811, -15284232878208, 5571686249095], [-22232970714312, -886059514917, -19303770969081, -28629583498637, -16625737313744, -28182948658640], [-40460036998551, -17685686782765, -43866529925762, -42174837818786, -52692927132517, -57521680068145], [-37765728894440, -64666785181177, -54151418023809, -70767694105516, -47224757668162, -53306375480685], [-62190198865689, -43837804175926, -71200229935200, -42586094689030, -69322219042306, -61419447631667], [-42415805537971, -66207888501344, -60018079924517, -50108935148760, -74812702099541, -49043522437360], [-54180359735513, -50259985295637, -30659191250229, -48221869753965, -43915078374393, -41660577769549], [-21983083621952, -31976727218436, -40795488113357, -45183524712171, -44776391337019, -12071645540955], [-21775776871746, -27135798355494, -20684441102378, -20814463747227, -3068915172240]]⟩

private def tGate : Row2Gate :=
  ⟨73786976294838206464,[[889, 666, 215, 279, 226, 17], [430, 794, 151, 377, 1021, 809], [333, 50, 167, 42, 383, 858], [802, 489, 852, 941, 204, 579], [555, 66, 838, 768, 197, 879], [95, 234, 791]],[[195, 195, 757, 88, 812, 140], [46, 769, 348, 83, 808, 146], [576, 44, 38, 42, 1022, 430], [324, 41, 478, 884, 929, 471], [631, 541, 642, 284]],[[-89, -186, -582, -655, -1211, -792062], [2082132670, -995384129745, 10816105782275, 15812255570447, 8681436628040, 62360806891285], [16914255665120, 97023321633991, 55506041776279, 102048554450267, 143569817653178, 112908564842578], [151448117077737, 187796100644193, 143161584286462, 210102456957154, 230213055841448, 215597326404929], [247718658066542, 205502158899954, 265811572559259, 250092719704605, 272617807326945, 248420415512007], [240951034684483, 243672747620838, 245694102847490, 290963510888279, 240735895378460, 296410898699984], [260090979560683, 252373441920269, 308550023782330, 292005948404015, 251151439615498, 306506021191343], [229431382851304, 218418580774700, 205373067978482, 167883864812697, 187756553602330, 188851869115684], [149859960078336, 121638328671754, 129455129116480, 158737890912724, 169697599126682, 143007438664813], [90464116609740, 98608451765634, 113085660276001, 96275576677580, 78640476267047, 23901700915702], [2132916752636]]⟩

private def beamGate : Row2Gate :=
  ⟨8796093022208,[[748, 521, 799, 499, 371, 134], [222, 1007, 806, 775, 904, 370], [300, 498, 259, 230, 222, 534], [17, 1016, 805, 36, 481, 860], [113, 206, 391, 898, 264, 155], [931, 545, 462]],[[817, 746, 758, 642, 231, 381], [1004, 234, 232, 998, 138, 151], [25, 640, 243, 737, 97, 251], [19, 96, 941, 719, 547, 416], [1030]],[[-370, -745, -1312, -1612, -15988, -281], [13301597, 8473817, 10366816, 17026728, 18306152, 23557534], [24153970, 27446418, 16538588, 26459793, 33594556, 50116501], [34169286, 47054033, 36606918, 54356040, 56011388, 61797818], [52024343, 49556718, 55305625, 56323926, 70705700, 47975334], [52197799, 48208849, 58968499, 60885714, 58040533, 52538768], [40212947, 50034213, 58218823, 49045806, 44520856, 44295595], [35753310, 37365081, 36750945, 30331191, 32365378, 23339254], [30945378, 22982521, 27117406, 10387806, 11026191, 17132833], [5953242, 9400777, -15926, -11330]]⟩

private def qSqGate : Row2Gate :=
  ⟨536870912,[[86, 381, 307, 528, 782, 34], [912, 896, 424, 971, 781, 508], [735, 19, 840, 495, 508, 576], [147, 120, 479, 434, 595, 693], [765, 76, 262, 87, 256, 96], [560, 604, 86]],[[637, 582, 483, 274, 504, 513], [392, 644, 517, 606, 502, 712], [123, 589]],[[-288, -581, -974, -1101, -1498, -1856], [-1865, -2116, -2485, -2725, -3104, -3502], [-2831, -3634, -2898, -3192, -2495, -3051], [-2102, -2759, -2377, -3568, -1997, -2506], [-1543, -2479, -1404, -328, -788, -297], [-971, -871, -545, -384, -537, -60], [-1145, -209, 148, 937, 491, 346], [96, 430, 1176, 458, 532]]⟩

private def nSqGate : Row2Gate :=
  ⟨140737488355328,[[205, 50, 431, 465, 646, 555], [52, 52, 180, 248, 858, 504], [887, 268, 380, 710, 220, 582], [938, 248, 913, 953, 442, 590], [162, 335, 455, 932, 39, 923], [979, 375, 654]],[[931, 858, 159, 689, 270, 630], [895, 845, 808, 512, 908, 816], [75, 589]],[[-421, -852, -1180, -1472, -1726, -2376], [-2190, -2704, -3548, -3253, -4295, -4891], [221127458, -42431135, 171262560, 111956277, 315170010, 106355854], [364173649, -35064645, 374628084, 38906596, 471927704, 279103984], [477274789, 155465282, 481387701, 707787614, 515349392, 585926224], [297232925, 446040115, 393207642, 627922896, 279630975, 468447592], [47224128, 377482903, 355122624, 509808166, 304388270, 188614231], [215822868, 112509798, 275021440, 73363078, 89286117]]⟩

private def forwardGate : Row2Gate :=
  ⟨562949953421312,[[287, 446, 666, 920, 491, 545], [495, 51, 351, 990, 942, 198], [685, 583, 218, 112, 366, 693], [933, 501, 81, 927, 718, 431], [134, 720, 490, 247, 772, 398], [102, 856, 179]],[[891, 711, 799, 723, 90, 879], [937, 894, 235, 317, 565, 473], [923, 405, 704, 533, 775, 452], [50, 390, 688, 708, 114]],[[-403, -766, -1367, -1680, -2026, -2591], [211542978, 25495831, 519202213, 511239767, 936799329, 895851531], [793705865, 811785550, 1185921438, 892783847, 1570141696, 1042610218], [1882105199, 1666823666, 2584841907, 3022217770, 2527382820, 2442959605], [2954229768, 2358753308, 4000126141, 3761062306, 3487246675, 3463612718], [2970947871, 3552714657, 3676873175, 4431485583, 2769573589, 4443184170], [3974445987, 3896165753, 4359091822, 4095243721, 2873254649, 3762192167], [2771862600, 2814177977, 2863798424, 1730602984, 2383279852, 2145410870], [2632359453, 1401839778, 1974565729, 1271345692, 1237812917, 1366637575], [418638225, 431370504]]⟩

def centerOneRow2AResidueBlocks : List ZP := [[110, 260, 762, 633, 648, 27], [130, 114, 312, 7, 819, 132], [740, 485, 16, 679, 696, 289], [595, 413, 1016, 777, 195, 366], [632, 26, 521, 503, 259, 816], [560, 31, 903]]
def centerOneRow2AResidue : ZP := centerOneRow2AResidueBlocks.flatten
private def aGate : Row2Gate :=
  ⟨2147483648,centerOneRow2AResidueBlocks,[[133, 905, 491, 556, 409, 27], [974, 383, 385, 950, 32, 438], [102, 11, 210, 309, 968, 537], [729, 946, 709, 4, 528, 787], [130, 962, 255, 388, 1011, 623], [42, 218]],[[148, -7, 160, 266, 290, 209], [-297, -169, -438, 192, 1201, 297], [1623, 846, -26, 476, -705, -260], [-278, -485, -136, -1280, -492, -910], [-1858, 76, -986, -1624, 202, -606], [-2214, -1029, -425, -843, -912, -582], [-284, -832, -1022, -1115, -533, -133], [-965, -1952, -519, -1081, -1684, -1088], [246, -475, 206, 249, 93, 274], [111, 660, 233, -237, 821, 617], [374, 865, 614, 453, 80]]⟩

private def qyGate : Row2Gate :=
  ⟨137438953472,[[419, 639, 879, 393, 933, 483], [439, 209, 708, 989, 401, 188], [354, 835, 798, 562, 810, 112], [203, 275, 439, 847, 899, 51], [490, 954, 555, 636, 270, 620], [684, 703, 513]],[[550, 996, 75, 105, 340, 129], [305, 503, 783, 513, 412, 436], [490, 442]],[[-249, -725, -933, -1081, -1176, -1535], [-1413, -1234, -2113, -2264, -2377, -2233], [468533, 39017, 437956, 393683, 710123, 404492], [897940, 257594, 804523, 286694, 1020656, 850512], [1223684, 661469, 1169304, 1605057, 1303450, 1550588], [1016549, 1137696, 1028097, 1347037, 843100, 1052777], [308315, 812524, 790739, 1132603, 709299, 500896], [426163, 302304, 601620, 197775, 218062]]⟩

private def pairGate : Row2Gate :=
  ⟨140737488355328,[[99, 691, 50, 806, 688, 407], [584, 779, 469, 316, 811, 944], [813, 870, 556, 546, 767, 761], [359, 337, 742, 663, 31, 236], [680, 394, 654, 330, 516, 517], [789, 676, 836]],[[2, 972, 606, 58, 124, 204], [222, 553, 17, 297, 394, 292], [766, 441]],[[-1, -441, -760, -1040, -1004, -1251], [-1532, -1247, -1291, -1855, -495, 938027], [219799879, -41673577, 170735052, 112196240, 313847956, 106937369], [361996600, -34227632, 372789686, 40086834, 470567470, 279001212], [474927600, 155818063, 481090979, 705581543, 514543665, 583311195], [296458763, 444684871, 392819016, 625569391, 279209824, 465908501], [47923579, 376626208, 355016089, 507832059, 303263774, 187963786], [215147904, 112806457, 273613832, 73206792, 88632995]]⟩

private def tripleGate : Row2Gate :=
  ⟨274877906944,[[492, 309, 818, 268, 438, 495], [183, 194, 720, 24, 605, 992], [921, 1010, 971, 523, 803, 955], [617, 292, 421, 39, 1025, 595], [643, 376, 235, 687, 907, 511], [765, 964, 480]],[[791, 76, 404, 106, 760, 168], [396, 654, 1001, 758, 74, 382], [363, 437, 830, 923, 468, 246], [223, 957, 740, 24, 620]],[[-358, -429, -799, -691, -1345, -1292], [44876, 311955, 8114, 501752, 409584, 524149], [578453, 904937, 551752, 820904, 839591, 1169940], [1170496, 1383179, 1356606, 1585363, 1919180, 1685277], [1901719, 1714231, 1892970, 2005428, 1826090, 1892444], [1876608, 1741475, 1867621, 1815152, 1977796, 1719053], [1853418, 1741012, 1980217, 1191166, 1425616, 1353699], [1503107, 959471, 984468, 737534, 992777, 1127428], [1045421, 947616, 645893, 588595, 542249, 668315], [298188, 244216]]⟩

def centerOneRow2DResidueBlocks : List ZP := [[144, 763, 1009, 598, 70, 441], [251, 668, 937, 82, 742, 183], [668, 985, 654, 705, 488, 444], [320, 528, 1018, 148, 589, 52], [527, 565, 988, 528, 686, 781], [506, 538, 559]]
def centerOneRow2DResidue : ZP := centerOneRow2DResidueBlocks.flatten
private def dGate : Row2Gate :=
  ⟨4294967296,centerOneRow2DResidueBlocks,[[493, 496, 441, 549, 649, 359], [928, 975, 375, 496, 119, 417], [922, 739, 862, 734, 753, 584], [868, 84, 3, 271, 99, 525], [70, 140, 585, 928, 918, 790], [701, 747]],[[1526, 2162, 4408, 4900, 5406, 7292], [5890, 7675, 7983, 8993, 9759, 13991], [14061, 17852, 16748, 19808, 20517, 21523], [23533, 22060, 20116, 23633, 25498, 26121], [30320, 28429, 25103, 33504, 30532, 32485], [31360, 31662, 34236, 35899, 34262, 32875], [30369, 28227, 29794, 29538, 28883, 26756], [24912, 21996, 24552, 22461, 20187, 19086], [16207, 15951, 13119, 12629, 13762, 11803], [14318, 11274, 9662, 7999, 6693, 7454], [7099, 5362, 4984, 4367, 1989]]⟩


private def row2P := centerOnePaidOrdinaryPairs (2:Fin 3)
private def row2R0 := centerOnePaidRawExpr (0:Fin 3)
private def row2K := centerOneOrdinaryDefectExpr centerOnePaidRawExpr
private def row2Q := centerOneOrdinaryQExpr row2P
private def row2Y := centerOneOrdinaryYExpr row2P
private def row2H := centerOnePaidWordExpr centerOneTerminalHop (2:Fin 3)
private def row2E := centerOnePaidWordExpr centerOneTerminalHead (2:Fin 3)
private def row2J := centerOnePaidWordExpr centerOneTerminalShift (2:Fin 3)
private def row2N := centerOnePaidNodalOfWords (2:Fin 3) row2H row2E row2J
private def row2MExpr := row2R0 ⊠ row2H
private def row2TExpr := row2R0 ⊠ row2J ⊞ row2K ⊠ row2E

private def mShort : Expr := .atom mGate.remBlocks.flatten
private def tShort : Expr := .atom tGate.remBlocks.flatten
private def beamShort : Expr := .atom beamGate.remBlocks.flatten
private def qSqShort : Expr := .atom qSqGate.remBlocks.flatten
private def nSqShort : Expr := .atom nSqGate.remBlocks.flatten
private def forwardShort : Expr := .atom forwardGate.remBlocks.flatten
private def qyShort : Expr := .atom qyGate.remBlocks.flatten
private def pairShort : Expr := .atom pairGate.remBlocks.flatten
private def tripleShort : Expr := .atom tripleGate.remBlocks.flatten

private def row2BEExpr : Expr :=
  ((.coeff (-44) row2Q ⊞ .coeff 24 row2Y) ⊟ .coeff 24 row2K) ⊠ mShort ⊟
    (.coeff 24 row2Q ⊟ .coeff 12 row2Y) ⊠ tShort

private def row2QSq := row2Q ⊠ row2Q
private def row2NSq := row2P.x ⊠ row2P.x

private def row2FExpr : Expr :=
  qSqShort ⊠ (.coeff (-3360) row2Q ⊞ .coeff 30 row2P.x) ⊞
    nSqShort ⊠ (.coeff 8343 row2Q ⊟ .coeff 2226 row2P.x)

private def row2AExpr := forwardShort ⊠ beamShort

private def row2L1 := row2Y ⊟ row2Q
private def row2L2 := row2Y ⊟ .coeff 2 row2Q
private def row2L3 := row2Y ⊟ .coeff 3 row2Q
private def row2QY := row2Q ⊠ row2Y
private def row2Pair := row2L1 ⊠ row2L2
private def row2Triple := pairShort ⊠ row2L3
private def row2DExpr := qyShort ⊠ beamShort ⊞ (.coeff 4 tripleShort) ⊠ mShort

private theorem m_check : gateCheck row2MExpr mGate=true := by decide
private theorem t_check : gateCheck row2TExpr tGate=true := by decide
private theorem beam_check : gateCheck row2BEExpr beamGate=true := by decide
private theorem qsq_check : gateCheck row2QSq qSqGate=true := by decide
private theorem nsq_check : gateCheck row2NSq nSqGate=true := by decide
private theorem forward_check : gateCheck row2FExpr forwardGate=true := by decide
private theorem a_check : gateCheck row2AExpr aGate=true := by decide
private theorem qy_check : gateCheck row2QY qyGate=true := by decide
private theorem pair_check : gateCheck row2Pair pairGate=true := by decide
private theorem triple_check : gateCheck row2Triple tripleGate=true := by decide
private theorem d_check : gateCheck row2DExpr dGate=true := by decide

variable {R : Type*} [CommRing R]

/-- The third ordinary pair has z=r literally. This law does not
divide by r, d, the head, or any of the clock factors. -/
private theorem be_scalar (r d H E J q y M T : R) (hm : r*H=M) (ht : r*J+d*E=T) :
    (-44*q+24*y)*(r*H)+24*((-r)*d*H)+(24*q-12*y)*((-r)*J-d*E)=
      ((-44*q+24*y)-24*d)*M-(24*q-12*y)*T := by
  rw [←hm,←ht]
  ring

private theorem cubic_scalar (a b c d n q Q2 N2 : R) (hq : q*q=Q2) (hn : n*n=N2) :
    a*(q*q*q)+b*(n*q*q)+c*(n*n*q)-d*(n*n*n)=Q2*(a*q+b*n)+N2*(c*q-d*n) := by
  rw [←hq,←hn]
  ring

private theorem ze_scalar (c q y b B l1 l2 l3 m M U P12 P123 : R)
    (hb : b=B) (hm : m=M) (hU : q*y=U) (hp : l1*l2=P12) (ht : P12*l3=P123) :
    q*y*b+c*l1*l2*l3*m=U*B+c*P123*M := by
  rw [←hb,←hm,←hU,←ht,←hp]
  ring

private theorem row2_be_split (g : R)
    (hm : Packing.read g row2MExpr=Packing.read g mShort)
    (ht : Packing.read g row2TExpr=Packing.read g tShort) :
    Packing.read g (centerOneBEExpr row2Q row2Y row2N)=Packing.read g row2BEExpr := by
  change Packing.read g
    ((.coeff (-44) row2Q ⊞ .coeff 24 row2Y) ⊠ row2MExpr ⊞
      .coeff 24 ((.coeff (-1) row2R0) ⊠ row2K ⊠ row2H) ⊞
      (.coeff 24 row2Q ⊟ .coeff 12 row2Y) ⊠
        ((.coeff (-1) row2R0) ⊠ row2J ⊟ row2K ⊠ row2E))=_
  simp only [row2BEExpr,row2MExpr,Packing.read,Int.cast_neg,Int.cast_ofNat,Int.cast_one,neg_one_mul]
  exact be_scalar (Packing.read g row2R0) (Packing.read g row2K)
    (Packing.read g row2H) (Packing.read g row2E) (Packing.read g row2J)
    (Packing.read g row2Q) (Packing.read g row2Y) (Packing.read g mShort) (Packing.read g tShort)
    hm ht

private theorem row2_forward_split (g : R)
    (hq : Packing.read g row2QSq=Packing.read g qSqShort)
    (hn : Packing.read g row2NSq=Packing.read g nSqShort) :
    Packing.read g (centerOneForwardExpr row2P.x row2Q)=Packing.read g row2FExpr := by
  let n:=Packing.read g row2P.x
  let q:=Packing.read g row2Q
  change ((-3360:ℤ):R)*(q*q*q)+((30:ℤ):R)*(n*q*q)+((8343:ℤ):R)*(n*n*q)-((2226:ℤ):R)*(n*n*n)=
    Packing.read g qSqShort*(((-3360:ℤ):R)*q+((30:ℤ):R)*n)+
      Packing.read g nSqShort*(((8343:ℤ):R)*q-((2226:ℤ):R)*n)
  exact cubic_scalar _ _ _ _ n q _ _ hq hn

private theorem row2_double_z_split (g : R)
    (hb : Packing.read g (centerOneBEExpr row2Q row2Y row2N)=Packing.read g beamShort)
    (hm : Packing.read g row2MExpr=Packing.read g mShort)
    (hy : Packing.read g row2QY=Packing.read g qyShort)
    (hp : Packing.read g row2Pair=Packing.read g pairShort)
    (ht : Packing.read g row2Triple=Packing.read g tripleShort) :
    Packing.read g (centerOneOrdinaryDoubleZExpr row2P row2N)=Packing.read g row2DExpr := by
  change Packing.read g row2Q*Packing.read g row2Y*Packing.read g (centerOneBEExpr row2Q row2Y row2N)+
      ((4:ℤ):R)*Packing.read g row2L1*Packing.read g row2L2*Packing.read g row2L3*Packing.read g row2MExpr=
    Packing.read g qyShort*Packing.read g beamShort+
      ((4:ℤ):R)*Packing.read g tripleShort*Packing.read g mShort
  exact ze_scalar _ _ _ _ _ _ _ _ _ _ _ (Packing.read g pairShort) _ hb hm hy hp ht

theorem actual_center_one_row2_ordinary_AZ_residues
    (f : PointField→+*R) (g : R) (root : eval monicComplement g=0) :
    let p:=archiveRawReducedDeck g (559:R) (1:R)
    let d:=-g*verticalRest (1:Fin 3) (1:R)*archiveRawNormalizedR g (559:R) (1:R) 2
    ordinaryA 1 g (1:R) (archiveCleanForwardNumerator (559:R)) p d (2:Fin 3)=eval centerOneRow2AResidue g ∧
      2*ordinaryZ 1 g (1:R) p d (2:Fin 3)=eval centerOneRow2DResidue g := by
  have words : CenterOnePaidWordReads g (2:Fin 3) row2H row2E row2J :=
    actual_center_one_paid_word_reads f g root (2:Fin 3)
  have az:=actual_center_one_paid_AZ_of_word_reads f g (2:Fin 3) row2H row2E row2J words
  have hm : Packing.read g row2MExpr=Packing.read g mShort := gateRead f g root _ mGate m_check
  have ht : Packing.read g row2TExpr=Packing.read g tShort := gateRead f g root _ tGate t_check
  have hb : Packing.read g (centerOneBEExpr row2Q row2Y row2N)=Packing.read g beamShort :=
    (row2_be_split g hm ht).trans (gateRead f g root _ beamGate beam_check)
  have hq : Packing.read g row2QSq=Packing.read g qSqShort := gateRead f g root _ qSqGate qsq_check
  have hn : Packing.read g row2NSq=Packing.read g nSqShort := gateRead f g root _ nSqGate nsq_check
  have hf : Packing.read g (centerOneForwardExpr row2P.x row2Q)=Packing.read g forwardShort :=
    (row2_forward_split g hq hn).trans (gateRead f g root _ forwardGate forward_check)
  have ha : Packing.read g (centerOneOrdinaryAExpr row2P row2N)=Packing.read g row2AExpr := by
    change Packing.read g (centerOneForwardExpr row2P.x row2Q)*
      Packing.read g (centerOneBEExpr row2Q row2Y row2N)=Packing.read g forwardShort*Packing.read g beamShort
    rw [hf,hb]
  have hy : Packing.read g row2QY=Packing.read g qyShort := gateRead f g root _ qyGate qy_check
  have hp : Packing.read g row2Pair=Packing.read g pairShort := gateRead f g root _ pairGate pair_check
  have hv : Packing.read g row2Triple=Packing.read g tripleShort :=
    gateRead f g root _ tripleGate triple_check
  have hd:=row2_double_z_split g hb hm hy hp hv
  exact ⟨az.1.trans (ha.trans (gateRead f g root row2AExpr aGate a_check)),
    az.2.trans (hd.trans (gateRead f g root row2DExpr dGate d_check))⟩

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter1Sparse
