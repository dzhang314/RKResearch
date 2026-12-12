module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1PaidMinorAssembly
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1Row0AZResidues
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1Row1AZResidues
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1Row2AZResidues
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter2SuffixPilot
import Mathlib.Tactic.FinCases

@[expose] public section

/-! Link the selected actual omitted-row-three minor to the checked
scaled candidate. The read is precisely four times the actual
minor. Six actual row reads and seven local carries retain every
sign, wedge, and factor, at the original monic root. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter1Sparse
open NormalizedTable IntegerPolyRootReplay IntegerPolyRootReplay.Packing
open VerticalCenter1Record (monicComplement)
open VerticalCenter2Coefficients (checkedModBlocks read_mod_blocks prime_int_zero)

local infixl:65 " ⊞ " => Packing.Expr.plus
local infixl:65 " ⊟ " => Packing.Expr.minus
local infixl:70 " ⊠ " => Packing.Expr.times

private def h1Blocks : List ZP :=
  [monicComplement.take 6,(monicComplement.drop 6).take 6,(monicComplement.drop 12).take 6,
    (monicComplement.drop 18).take 6,(monicComplement.drop 24).take 6,(monicComplement.drop 30).take 6]

private theorem h1_blocks_exact : h1Blocks.flatten=monicComplement := by
  decide

private structure FinalMinorGate where
  radix : ℕ
  remBlocks : List ZP
  qBlocks : List ZP
  carryBlocks : List ZP

private def gateCheck (e : Expr) (C : FinalMinorGate) : Bool :=
  checkedModBlocks C.radix 1031 e h1Blocks C.remBlocks C.qBlocks C.carryBlocks

private theorem gateRead {R : Type*} [CommRing R] (f : PointField→+*R) (g : R)
    (root : eval monicComplement g=0) (e : Expr) (C : FinalMinorGate)
    (ok : gateCheck e C=true) :
    Packing.read g e=eval C.remBlocks.flatten g := by
  have hh : eval h1Blocks.flatten g=0 := by rw [h1_blocks_exact,root]
  exact read_mod_blocks g hh (prime_int_zero f) ok

private def p0Gate : FinalMinorGate :=
  ⟨2147483648,[[219, 9, 984, 782, 584, 433], [530, 6, 792, 447, 886, 445], [926, 368, 762, 55, 952, 711], [855, 294, 78, 218, 4, 312], [422, 7, 917, 909, 172, 415], [283, 465, 193]],[[148, 235, 928, 266, 15, 717], [461, 30, 358, 762, 780, 362], [900, 431, 482, 179, 839, 990], [319, 708, 3, 806, 167, 151], [482, 606, 999, 703, 491, 617], [586, 704]],[[-53, -48, -185, 35, 139, -69], [-474, -503, 200, -418, -1074, 10], [-1193, -925, -592, -1040, -1165, -1749], [-958, -1148, -1918, -1533, -2237, -870], [-1680, -1282, -1327, -2046, -1445, -2637], [-1779, -2328, -1109, -770, -2595, -942], [-1045, -972, -284, -1804, -841, -2249], [-584, -485, 238, -357, -938, -754], [77, -48, 481, 359, 807, 100], [246, -17, 599, 622, 379, 155], [361, 632, 693, 424, 188]]⟩

private def p1Gate : FinalMinorGate :=
  ⟨2147483648,[[499, 827, 201, 954, 7, 704], [931, 615, 412, 565, 875, 335], [814, 538, 495, 772, 400, 507], [51, 954, 450, 380, 596, 738], [512, 1029, 590, 575, 334, 3], [444, 297, 268]],[[810, 234, 185, 804, 601, 310], [177, 82, 21, 98, 122, 639], [334, 446, 888, 931, 570, 342], [1019, 876, 668, 134, 982, 997], [570, 90, 332, 219, 920, 243], [165, 934]],[[-305, -160, -116, 77, -308, -685], [-227, 382, 719, 1350, 1644, 789], [1822, 1405, 806, 1478, 752, 1464], [1305, 526, 916, 1306, 790, 137], [133, 694, 768, 1596, 949, 1040], [1564, 1834, 1411, 1693, 1461, 1763], [1282, 3172, 1417, 1995, 1610, 1008], [1875, 359, 749, 1833, 561, 755], [295, 1259, 1436, 893, 963, 1229], [2126, 2222, 2124, 1715, 1977, 1141], [671, 1029, 716, 451, 332]]⟩

private def p2Gate : FinalMinorGate :=
  ⟨2147483648,[[117, 979, 940, 506, 380, 694], [76, 973, 306, 589, 930, 32], [840, 123, 25, 472, 283, 1001], [505, 603, 24, 580, 604, 414], [263, 327, 164, 76, 243, 270], [180, 133, 112]],[[321, 297, 584, 578, 483, 525], [689, 449, 235, 648, 712, 360], [781, 167, 114, 391, 20, 703], [449, 357, 150, 466, 388, 328], [680, 146, 1030, 171, 917, 315], [222, 255]],[[-102, -103, -318, -199, -600, -700], [-677, -1083, -325, -580, -1051, -328], [-854, -651, -1060, -799, -236, -989], [253, -423, -669, -330, -930, -313], [-628, -310, 178, 196, 59, 198], [262, 1062, 750, 1176, 673, 2143], [1620, 1838, 1761, 1649, 1628, 1411], [1629, 1810, 1214, 2306, 972, 1890], [1669, 1518, 1426, 1033, 1145, 1450], [1497, 1515, 1306, 969, 814, 819], [982, 959, 866, 475, 207]]⟩

private def t0Gate : FinalMinorGate :=
  ⟨1073741824,[[504, 966, 484, 305, 459, 329], [583, 34, 150, 335, 370, 381], [456, 44, 516, 312, 647, 115], [939, 616, 1026, 38, 381, 759], [41, 491, 368, 309, 948, 661], [969, 48, 764]],[[178, 414, 559, 680, 215, 165], [546, 657, 268, 146, 423, 262], [256, 266, 720, 529, 159, 165], [729, 82, 272, 805, 840, 485], [145, 809, 164, 182, 688, 96], [840, 887]],[[31, -149, 122, 111, 507, 450], [66, -635, -693, -672, -447, -666], [294, 248, 453, -241, 190, -435], [246, 409, 378, -37, -672, -1554], [-509, -1005, -376, 445, 1632, 1565], [-332, 105, -44, -48, 87, -843], [-882, 704, -459, 778, 823, 642], [740, 375, -391, -572, 250, -556], [-98, 83, -470, -1370, -363, 306], [-405, 377, 1414, 494, 674, -83], [-389, 394, 122, 204, 124]]⟩

private def t1Gate : FinalMinorGate :=
  ⟨2147483648,[[492, 879, 488, 0, 745, 891], [131, 628, 709, 977, 52, 957], [799, 813, 919, 199, 299, 492], [617, 700, 606, 402, 460, 861], [364, 271, 1002, 28, 255, 804], [988, 971, 329]],[[288, 529, 660, 264, 586, 391], [94, 428, 474, 850, 409, 666], [412, 121, 582, 700, 396, 595], [423, 390, 329, 18, 796, 549], [187, 235, 557, 424, 210, 776], [839, 625]],[[137, 137, -190, 231, -505, 345], [-377, 549, 214, -221, 320, -145], [-450, 180, -72, -382, 43, -443], [-158, -797, -824, 79, -474, -83], [-516, 55, -109, 1663, 357, 13], [-291, -538, -147, -495, -431, 64], [1095, 156, -59, -476, 103, 177], [-215, -136, -781, -244, 22, 130], [51, 1139, 115, -77, 271, 138], [80, -35, 300, 354, -446, -1046], [-579, -56, 215, 85, 61]]⟩

private def t2Gate : FinalMinorGate :=
  ⟨1073741824,[[177, 422, 527, 283, 355, 782], [110, 514, 910, 545, 712, 685], [470, 370, 915, 707, 438, 624], [243, 974, 163, 556, 40, 745], [899, 827, 1023, 920, 98, 44], [839, 420, 885]],[[56, 216, 530, 909, 398, 126], [549, 230, 312, 733, 124, 1017], [456, 717, 688, 717, 106, 124], [777, 244, 504, 762, 810, 522], [642, 610, 377, 663, 65, 597], [561, 98]],[[-13, 8, 45, 226, 368, 350], [-226, -493, -684, -83, -614, -350], [-212, -1076, -1123, -1709, -2620, -1066], [-1976, -1522, -136, -1282, -768, -2425], [-2925, -1888, -4045, -2489, -2603, -3178], [-2407, -2927, -3445, -2000, -2662, -3534], [-2138, -2526, -2744, -1570, -3285, -2200], [-2204, -3094, -2063, -1860, -1648, -1578], [-983, -829, -1614, -1010, -1296, -1040], [-696, -652, -569, -182, -437, -449], [21, 191, 139, 108, 98]]⟩

def centerOneScaledOmittedMinorCandidateBlocks : List ZP := [[915, 100, 281, 197, 1007, 780], [378, 879, 850, 321, 530, 311], [897, 87, 442, 819, 842, 609], [715, 808, 336, 1022, 817, 880], [619, 217, 164, 981, 442, 487], [552, 755, 697]]
def centerOneScaledOmittedMinorCandidate : ZP :=
  centerOneScaledOmittedMinorCandidateBlocks.flatten
private def finalGate : FinalMinorGate :=
  ⟨4611686018427387904,centerOneScaledOmittedMinorCandidateBlocks,[[987, 774, 886, 797, 85, 774], [851, 821, 980, 1, 700, 424], [842, 84, 205, 191, 465, 380], [708, 300, 143, 594, 364, 578]],[[-447, -842, -480671016, -1146004858, -1431148168, -768530844], [-964057336, 1452267886609, 3372365890579, 2653762891555, 5139678993163, 3326607695682], [2429903018268, 7427933890838, 402659018183, 462709340740, -789274763508, 3563104213827], [-1797799220537, 4263206865971, -3063955980325, 2709008794565, -943544959874, 6729588997616], [-1820933642618, 10139342962553, -2126646338904, 7938852804361, 2771936644320, 5302293095370], [607897278509, -2250231816387, 1744443550582, 2791746342994, 6489682924529, 7606648332565], [5017783385227, 11174675919354, 9206923281413, 12868098539185, 10666658283025, 7315095983594], [10011793782101, 6202005936267, 4102879825828, 8201046500518, 4768093672860, 10565032936770], [-1559954723374, 4949260505210, 4881855490811, 7270734081167, 6853049062985, -1700693081481], [4038877281000, -1668632245702, 3055475206706]]⟩


private def rowA : Fin 3→Expr :=
  ![.atom centerOneRow0AResidue,.atom centerOneRow1AResidue,.atom centerOneRow2AResidue]

private def rowD : Fin 3→Expr :=
  ![.atom centerOneRow0DResidue,.atom centerOneRow1DResidue,.atom centerOneRow2DResidue]

private def pairExpr : Fin 3→Expr :=
  ![rowD 1 ⊠ rowD 2,rowD 0 ⊠ rowD 2,rowD 0 ⊠ rowD 1]

private def pairShort : Fin 3→Expr :=
  ![.atom p0Gate.remBlocks.flatten,.atom p1Gate.remBlocks.flatten,.atom p2Gate.remBlocks.flatten]

private def termExpr (i : Fin 3) : Expr := rowA i ⊠ pairShort i

private def termShort : Fin 3→Expr :=
  ![.atom t0Gate.remBlocks.flatten,.atom t1Gate.remBlocks.flatten,.atom t2Gate.remBlocks.flatten]

private theorem pair0_check : gateCheck (pairExpr 0) p0Gate=true := by decide
private theorem pair1_check : gateCheck (pairExpr 1) p1Gate=true := by decide
private theorem pair2_check : gateCheck (pairExpr 2) p2Gate=true := by decide
private theorem term0_check : gateCheck (termExpr 0) t0Gate=true := by decide
private theorem term1_check : gateCheck (termExpr 1) t1Gate=true := by decide
private theorem term2_check : gateCheck (termExpr 2) t2Gate=true := by decide

private theorem final_check :
    gateCheck (centerOnePaidMinorAssembly termShort) finalGate=true := by
  decide

variable {R : Type*} [CommRing R]

private theorem fit_a (f : PointField→+*R) (g : R) (root : eval monicComplement g=0) :
    CenterOneOmittedAFits g rowA := by
  intro i
  fin_cases i
  · exact (actual_center_one_row0_ordinary_AZ_residues f g root).1
  · exact (actual_center_one_row1_ordinary_AZ_residues f g root).1
  · exact (actual_center_one_row2_ordinary_AZ_residues f g root).1

private theorem fit_d (f : PointField→+*R) (g : R) (root : eval monicComplement g=0) :
    CenterOneOmittedDoubleZFits g rowD := by
  intro i
  fin_cases i
  · exact (actual_center_one_row0_ordinary_AZ_residues f g root).2
  · exact (actual_center_one_row1_ordinary_AZ_residues f g root).2
  · exact (actual_center_one_row2_ordinary_AZ_residues f g root).2

private theorem pair_join (g : R) (a b c bc t : Expr)
    (hp : Packing.read g (b ⊠ c)=Packing.read g bc)
    (ht : Packing.read g (a ⊠ bc)=Packing.read g t) :
    Packing.read g a*Packing.read g b*Packing.read g c=Packing.read g t := by
  change Packing.read g b*Packing.read g c=Packing.read g bc at hp
  change Packing.read g a*Packing.read g bc=Packing.read g t at ht
  rw [mul_assoc,hp,ht]

/-- The selected actual minor has the recorded scaled read, without
cancelling 4 or asserting any invertibility of the candidate. -/
theorem actual_center_one_scaled_omitted_three_residue
    (f : PointField→+*R) (g : R) (root : eval monicComplement g=0) :
    4*archiveCenterMinor (1:Fin 3) g (559:R) (1:R) ((3:Fin 4).succAbove)=
      eval centerOneScaledOmittedMinorCandidate g := by
  have t0 : Packing.read g (rowA 0)*Packing.read g (rowD 1)*Packing.read g (rowD 2)=
      Packing.read g (termShort 0) :=
    pair_join g (rowA 0) (rowD 1) (rowD 2) (pairShort 0) (termShort 0)
      (gateRead f g root (pairExpr 0) p0Gate pair0_check)
      (gateRead f g root (termExpr 0) t0Gate term0_check)
  have t1 : Packing.read g (rowA 1)*Packing.read g (rowD 0)*Packing.read g (rowD 2)=
      Packing.read g (termShort 1) :=
    pair_join g (rowA 1) (rowD 0) (rowD 2) (pairShort 1) (termShort 1)
      (gateRead f g root (pairExpr 1) p1Gate pair1_check)
      (gateRead f g root (termExpr 1) t1Gate term1_check)
  have t2 : Packing.read g (rowA 2)*Packing.read g (rowD 0)*Packing.read g (rowD 1)=
      Packing.read g (termShort 2) :=
    pair_join g (rowA 2) (rowD 0) (rowD 1) (pairShort 2) (termShort 2)
      (gateRead f g root (pairExpr 2) p2Gate pair2_check)
      (gateRead f g root (termExpr 2) t2Gate term2_check)
  exact (actual_center_one_paid_minor_assembly f g rowA rowD termShort
    (fit_a f g root) (fit_d f g root) t0 t1 t2).trans
      (gateRead f g root (centerOnePaidMinorAssembly termShort) finalGate final_check)

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter1Sparse
