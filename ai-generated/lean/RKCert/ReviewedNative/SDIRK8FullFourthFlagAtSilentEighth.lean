module

public import Init

/-! Source-bound finite certificates for full nonfirst fourth-flag rank at an actual silent eighth. -/
@[expose] public section
namespace RKCert.Portable.SDIRK8FullFourthFlagAtSilentEighth
set_option maxRecDepth 50000
def pack (a : List Nat) : Nat := a.foldr (fun x y => x + (2^32)*y) 0
def gate (p : Nat) (f h u v a : List Nat) : Bool :=
  decide (f.length ≤ 21 ∧ h.length ≤ 21 ∧ u.length ≤ 21 ∧ v.length ≤ 21 ∧ a.length ≤ 42) &&
  [f,h,u,v].all (fun z => z.all (fun n => decide (n<p))) &&
  a.all (fun n => decide (1+p*n < 2^32)) && decide (42*(p-1)^2 < 2^32) &&
  pack f * pack u + pack h * pack v == 1 + p * pack a
def arithmeticNoCommonGaussian1031f : List Nat := [992, 448, 783, 714, 798, 1028, 768, 871, 953, 758]
def arithmeticNoCommonGaussian1031h : List Nat := [874, 169, 565, 117, 5, 295, 865, 996, 454, 666, 570, 353, 668, 215, 644, 301, 291, 60, 945, 192, 849]
def arithmeticNoCommonGaussian1031u : List Nat := [236, 829, 195, 580, 938, 407, 467, 989, 674, 453, 925, 675, 418, 961, 807, 390, 177, 265, 154, 568]
def arithmeticNoCommonGaussian1031v : List Nat := [887, 608, 649, 506, 94, 629, 958, 972, 179]
def arithmeticNoCommonGaussian1031a : List Nat := [979, 1561, 1863, 2405, 2651, 3408, 4839, 6465, 6658, 7183, 7159, 7068, 8405, 8690, 8459, 8056, 7488, 6683, 6742, 6631, 5964, 5280, 4108, 3287, 2535, 2526, 1951, 1472, 565]
theorem arithmeticNoCommonGaussian1031 : gate 1031 arithmeticNoCommonGaussian1031f arithmeticNoCommonGaussian1031h arithmeticNoCommonGaussian1031u arithmeticNoCommonGaussian1031v arithmeticNoCommonGaussian1031a = true := by decide
def arithmeticNoCommonGaussian1129f : List Nat := [458, 188, 619, 833, 720, 294, 11, 497, 97, 563]
def arithmeticNoCommonGaussian1129h : List Nat := [987, 989, 827, 1014, 977, 138, 97, 237, 982, 305, 557, 853, 822, 380, 28, 714, 1065, 990, 788, 344, 933]
def arithmeticNoCommonGaussian1129u : List Nat := [112, 1092, 64, 875, 764, 976, 1048, 1106, 294, 989, 82, 973, 1085, 24, 193, 905, 26, 709, 526, 169]
def arithmeticNoCommonGaussian1129v : List Nat := [560, 256, 538, 785, 486, 474, 21, 440, 376]
def arithmeticNoCommonGaussian1129a : List Nat := [535, 1176, 1374, 2895, 3589, 3964, 4018, 4428, 5063, 4532, 4807, 4840, 4776, 4229, 4367, 4793, 4379, 3441, 4406, 4286, 4468, 3524, 2818, 2236, 2116, 1342, 887, 755, 395]
theorem arithmeticNoCommonGaussian1129 : gate 1129 arithmeticNoCommonGaussian1129f arithmeticNoCommonGaussian1129h arithmeticNoCommonGaussian1129u arithmeticNoCommonGaussian1129v arithmeticNoCommonGaussian1129a = true := by decide
def arithmeticNoOrdinaryDuplicate1031f : List Nat := [442, 765, 405, 156, 235, 34, 575, 95, 884, 1]
def arithmeticNoOrdinaryDuplicate1031h : List Nat := [993, 615, 191, 501, 873, 893, 743, 46, 1016]
def arithmeticNoOrdinaryDuplicate1031u : List Nat := [934, 208, 291, 473, 456, 8, 769, 850]
def arithmeticNoOrdinaryDuplicate1031v : List Nat := [581, 48, 34, 142, 337, 612, 189, 670, 744]
def arithmeticNoOrdinaryDuplicate1031a : List Nat := [960, 1175, 815, 1090, 1836, 2027, 2348, 2572, 4492, 2558, 2288, 2360, 2555, 2291, 1490, 1423, 734]
theorem arithmeticNoOrdinaryDuplicate1031 : gate 1031 arithmeticNoOrdinaryDuplicate1031f arithmeticNoOrdinaryDuplicate1031h arithmeticNoOrdinaryDuplicate1031u arithmeticNoOrdinaryDuplicate1031v arithmeticNoOrdinaryDuplicate1031a = true := by decide
def arithmeticNoOrdinaryDuplicate1129f : List Nat := [71, 251, 340, 950, 649, 933, 369, 45, 688, 1]
def arithmeticNoOrdinaryDuplicate1129h : List Nat := [168, 330, 423, 69, 198, 491, 460, 581, 697]
def arithmeticNoOrdinaryDuplicate1129u : List Nat := [1109, 833, 292, 1043, 331, 400, 761, 1117]
def arithmeticNoOrdinaryDuplicate1129v : List Nat := [620, 93, 887, 870, 342, 417, 977, 909, 784]
def arithmeticNoOrdinaryDuplicate1129a : List Nat := [162, 494, 929, 1776, 2431, 2882, 3230, 3289, 4675, 4061, 3873, 3566, 2747, 2111, 1899, 1646, 485]
theorem arithmeticNoOrdinaryDuplicate1129 : gate 1129 arithmeticNoOrdinaryDuplicate1129f arithmeticNoOrdinaryDuplicate1129h arithmeticNoOrdinaryDuplicate1129u arithmeticNoOrdinaryDuplicate1129v arithmeticNoOrdinaryDuplicate1129a = true := by decide
def arithmeticNotConstant1031f : List Nat := [392, 347, 172, 905, 31]
def arithmeticNotConstant1031h : List Nat := [902, 632, 526, 744, 945]
def arithmeticNotConstant1031u : List Nat := [549, 988, 638, 8]
def arithmeticNotConstant1031v : List Nat := [917, 364, 309, 914]
def arithmeticNotConstant1031a : List Nat := [1011, 1441, 1628, 2701, 2814, 1614, 969, 838]
theorem arithmeticNotConstant1031 : gate 1031 arithmeticNotConstant1031f arithmeticNotConstant1031h arithmeticNotConstant1031u arithmeticNotConstant1031v arithmeticNotConstant1031a = true := by decide
def arithmeticNotConstant1129f : List Nat := [180, 468, 407, 902, 1017]
def arithmeticNotConstant1129h : List Nat := [625, 912, 1039, 362, 386]
def arithmeticNotConstant1129u : List Nat := [33, 680, 704, 103]
def arithmeticNotConstant1129v : List Nat := [471, 400, 185, 843]
def arithmeticNotConstant1129a : List Nat := [266, 724, 1265, 1715, 2010, 2184, 1050, 381]
theorem arithmeticNotConstant1129 : gate 1129 arithmeticNotConstant1129f arithmeticNotConstant1129h arithmeticNotConstant1129u arithmeticNotConstant1129v arithmeticNotConstant1129a = true := by decide
def starNoCommonGaussian1031f : List Nat := [166, 968, 32, 1028, 136, 261, 174, 509, 451, 727]
def starNoCommonGaussian1031h : List Nat := [789, 888, 776, 91, 935, 915, 900, 437, 855, 684, 933, 237, 871, 60, 324, 996, 218, 973, 948, 748, 219]
def starNoCommonGaussian1031u : List Nat := [707, 1021, 447, 320, 354, 659, 255, 645, 782, 51, 305, 605, 380, 172, 1014, 618, 88, 592, 489, 835]
def starNoCommonGaussian1031v : List Nat := [191, 429, 587, 103, 444, 682, 780, 62, 500]
def starNoCommonGaussian1031a : List Nat := [260, 1321, 2015, 2132, 2564, 2800, 4034, 3735, 4843, 4793, 5168, 4539, 4411, 3975, 4588, 4390, 4213, 4193, 4072, 3699, 4819, 3539, 3565, 3566, 2531, 1943, 1714, 1086, 695]
theorem starNoCommonGaussian1031 : gate 1031 starNoCommonGaussian1031f starNoCommonGaussian1031h starNoCommonGaussian1031u starNoCommonGaussian1031v starNoCommonGaussian1031a = true := by decide
def starNoCommonGaussian1129f : List Nat := [177, 95, 397, 605, 1069, 990, 293, 70, 1108, 440]
def starNoCommonGaussian1129h : List Nat := [223, 392, 385, 27, 948, 92, 779, 683, 657, 893, 602, 131, 817, 335, 334, 869, 747, 462, 133, 21, 561]
def starNoCommonGaussian1129u : List Nat := [519, 363, 90, 237, 839, 129, 305, 72, 651, 549, 359, 248, 765, 521, 356, 232, 937, 672, 784, 440]
def starNoCommonGaussian1129v : List Nat := [712, 401, 1123, 718, 467, 153, 231, 76, 961]
def starNoCommonGaussian1129a : List Nat := [222, 427, 831, 1136, 2201, 1880, 2761, 2522, 4023, 4316, 3877, 3396, 5309, 3751, 4285, 4045, 4730, 5210, 4623, 3606, 4736, 4007, 3562, 2971, 2570, 1670, 1288, 793, 649]
theorem starNoCommonGaussian1129 : gate 1129 starNoCommonGaussian1129f starNoCommonGaussian1129h starNoCommonGaussian1129u starNoCommonGaussian1129v starNoCommonGaussian1129a = true := by decide
def starNoOrdinaryDuplicate1031f : List Nat := [576, 241, 434, 797, 298, 769, 169, 524, 124, 1]
def starNoOrdinaryDuplicate1031h : List Nat := [241, 616, 629, 863, 658, 486, 81, 455, 573]
def starNoOrdinaryDuplicate1031u : List Nat := [525, 137, 873, 43, 86, 519, 661, 465]
def starNoOrdinaryDuplicate1031v : List Nat := [619, 637, 184, 157, 896, 134, 928, 276, 485]
def starNoOrdinaryDuplicate1031a : List Nat := [438, 718, 1542, 1745, 2027, 2949, 2442, 3613, 3363, 3579, 2503, 2275, 1799, 1209, 992, 424, 270]
theorem starNoOrdinaryDuplicate1031 : gate 1031 starNoOrdinaryDuplicate1031f starNoOrdinaryDuplicate1031h starNoOrdinaryDuplicate1031u starNoOrdinaryDuplicate1031v starNoOrdinaryDuplicate1031a = true := by decide
def starNoOrdinaryDuplicate1129f : List Nat := [121, 167, 686, 707, 667, 849, 111, 539, 177, 1]
def starNoOrdinaryDuplicate1129h : List Nat := [140, 873, 595, 1013, 699, 511, 425, 822, 785]
def starNoOrdinaryDuplicate1129u : List Nat := [1046, 138, 128, 120, 529, 32, 645, 792]
def starNoOrdinaryDuplicate1129v : List Nat := [104, 307, 1025, 110, 575, 159, 314, 57, 895]
def starNoOrdinaryDuplicate1129a : List Nat := [125, 288, 1089, 1832, 1893, 2782, 2129, 2784, 2725, 3761, 2829, 2763, 1971, 1157, 1076, 816, 623]
theorem starNoOrdinaryDuplicate1129 : gate 1129 starNoOrdinaryDuplicate1129f starNoOrdinaryDuplicate1129h starNoOrdinaryDuplicate1129u starNoOrdinaryDuplicate1129v starNoOrdinaryDuplicate1129a = true := by decide
def starNotConstant1031f : List Nat := [699, 454, 38, 510, 181]
def starNotConstant1031h : List Nat := [902, 632, 526, 744, 945]
def starNotConstant1031u : List Nat := [101, 441, 853, 58]
def starNotConstant1031v : List Nat := [827, 323, 257, 194]
def starNotConstant1031a : List Nat := [792, 1133, 1621, 1570, 1534, 1082, 554, 188]
theorem starNotConstant1031 : gate 1031 starNotConstant1031f starNotConstant1031h starNotConstant1031u starNotConstant1031v starNotConstant1031a = true := by decide
def starNotConstant1129f : List Nat := [220, 116, 85, 356, 912]
def starNotConstant1129h : List Nat := [625, 912, 1039, 362, 386]
def starNotConstant1129u : List Nat := [306, 682, 222, 924]
def starNotConstant1129v : List Nat := [996, 683, 15, 537]
def starNotConstant1129a : List Nat := [611, 1347, 1613, 1608, 1581, 1423, 648, 930]
theorem starNotConstant1129 : gate 1129 starNotConstant1129f starNotConstant1129h starNotConstant1129u starNotConstant1129v starNotConstant1129a = true := by decide
end RKCert.Portable.SDIRK8FullFourthFlagAtSilentEighth
end
