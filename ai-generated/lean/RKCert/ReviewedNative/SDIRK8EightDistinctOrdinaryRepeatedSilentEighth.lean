module

public import Init

/-! Repeated actual silent-eighth clock: Christoffel and ordinary fourth coefficient-field receipts. -/
@[expose] public section
namespace RKCert.Portable.SDIRK8EightDistinctOrdinaryRepeatedSilentEighth
set_option maxRecDepth 50000
def pack (a : List Nat) : Nat := a.foldr (fun x y => x + (2^32)*y) 0
def gate (p : Nat) (f h u v a : List Nat) : Bool :=
  decide (f.length ≤ 14 ∧ h.length ≤ 14 ∧ u.length ≤ 14 ∧ v.length ≤ 14 ∧ a.length ≤ 28) &&
  [f,h,u,v].all (fun z => z.all (fun n => decide (n<p))) &&
  a.all (fun n => decide (1+p*n < 2^32)) && decide (28*(p-1)^2 < 2^32) &&
  pack f * pack u + pack h * pack v == 1 + p * pack a
def arithmeticFactoredQuintic1031f : List Nat := [992, 448, 783, 714, 798, 1028, 768, 871, 953, 758]
def arithmeticFactoredQuintic1031h : List Nat := [869, 261, 408, 346, 808]
def arithmeticFactoredQuintic1031u : List Nat := [220, 952, 276, 437]
def arithmeticFactoredQuintic1031v : List Nat := [628, 500, 429, 229, 635, 741, 422, 847, 889]
def arithmeticFactoredQuintic1031a : List Nat := [741, 1592, 1583, 2126, 2652, 2891, 2837, 3015, 3526, 2883, 2291, 1569, 1018]
theorem arithmeticFactoredQuintic1031 : gate 1031 arithmeticFactoredQuintic1031f arithmeticFactoredQuintic1031h arithmeticFactoredQuintic1031u arithmeticFactoredQuintic1031v arithmeticFactoredQuintic1031a = true := by decide
def arithmeticFactoredQuintic1129f : List Nat := [458, 188, 619, 833, 720, 294, 11, 497, 97, 563]
def arithmeticFactoredQuintic1129h : List Nat := [500, 25, 1094, 3, 978]
def arithmeticFactoredQuintic1129u : List Nat := [287, 1065, 448, 601]
def arithmeticFactoredQuintic1129v : List Nat := [200, 22, 389, 552, 1120, 1116, 371, 410, 1052]
def arithmeticFactoredQuintic1129a : List Nat := [205, 494, 883, 1389, 2373, 2488, 2622, 2389, 2462, 1826, 2176, 633, 1211]
theorem arithmeticFactoredQuintic1129 : gate 1129 arithmeticFactoredQuintic1129f arithmeticFactoredQuintic1129h arithmeticFactoredQuintic1129u arithmeticFactoredQuintic1129v arithmeticFactoredQuintic1129a = true := by decide
def arithmeticFourthRepeat1031f : List Nat := [268, 611, 169, 509, 481, 663, 290, 50, 184, 658, 419, 39, 10, 1]
def arithmeticFourthRepeat1031h : List Nat := [687, 958, 880, 605]
def arithmeticFourthRepeat1031u : List Nat := [410, 193, 134]
def arithmeticFourthRepeat1031v : List Nat := [748, 570, 532, 762, 432, 554, 838, 112, 985, 651, 249, 505, 586]
def arithmeticFourthRepeat1031a : List Nat := [605, 1368, 1739, 2241, 2093, 2153, 2191, 1740, 1921, 2239, 1991, 1881, 1520, 1129, 798, 344]
theorem arithmeticFourthRepeat1031 : gate 1031 arithmeticFourthRepeat1031f arithmeticFourthRepeat1031h arithmeticFourthRepeat1031u arithmeticFourthRepeat1031v arithmeticFourthRepeat1031a = true := by decide
def arithmeticFourthRepeat1129f : List Nat := [207, 945, 164, 403, 23, 959, 1044, 229, 120, 333, 498, 542, 86, 1]
def arithmeticFourthRepeat1129h : List Nat := [376, 525, 338, 241]
def arithmeticFourthRepeat1129u : List Nat := [725, 614, 599]
def arithmeticFourthRepeat1129v : List Nat := [880, 1004, 227, 29, 154, 811, 857, 520, 1117, 1019, 520, 706, 124]
def arithmeticFourthRepeat1129a : List Nat := [426, 1463, 1535, 1453, 668, 1241, 1919, 2071, 1799, 1598, 1657, 1816, 1357, 715, 234, 27]
theorem arithmeticFourthRepeat1129 : gate 1129 arithmeticFourthRepeat1129f arithmeticFourthRepeat1129h arithmeticFourthRepeat1129u arithmeticFourthRepeat1129v arithmeticFourthRepeat1129a = true := by decide
def arithmeticLowerReverse1031f : List Nat := [268, 611, 169, 509, 481, 663, 290, 50, 184, 658, 419, 39, 10, 1]
def arithmeticLowerReverse1031h : List Nat := [869, 261, 408, 346, 808]
def arithmeticLowerReverse1031u : List Nat := [326, 386, 981, 117]
def arithmeticLowerReverse1031v : List Nat := [202, 17, 461, 606, 106, 203, 295, 53, 811, 667, 836, 353, 412]
def arithmeticLowerReverse1031a : List Nat := [255, 359, 1010, 1538, 1162, 1499, 1762, 1520, 1393, 1404, 2003, 1903, 2118, 1136, 951, 417, 323]
theorem arithmeticLowerReverse1031 : gate 1031 arithmeticLowerReverse1031f arithmeticLowerReverse1031h arithmeticLowerReverse1031u arithmeticLowerReverse1031v arithmeticLowerReverse1031a = true := by decide
def arithmeticLowerReverse1129f : List Nat := [207, 945, 164, 403, 23, 959, 1044, 229, 120, 333, 498, 542, 86, 1]
def arithmeticLowerReverse1129h : List Nat := [500, 25, 1094, 3, 978]
def arithmeticLowerReverse1129u : List Nat := [1003, 665, 1107, 12]
def arithmeticLowerReverse1129v : List Nat := [217, 381, 490, 368, 877, 416, 204, 423, 476, 236, 192, 302, 187]
def arithmeticLowerReverse1129a : List Nat := [280, 1135, 1341, 1927, 1489, 2154, 2894, 2675, 2454, 1488, 1488, 1837, 1576, 1090, 439, 264, 162]
theorem arithmeticLowerReverse1129 : gate 1129 arithmeticLowerReverse1129f arithmeticLowerReverse1129h arithmeticLowerReverse1129u arithmeticLowerReverse1129v arithmeticLowerReverse1129a = true := by decide
def arithmeticOrdinalQuartic1031f : List Nat := [268, 611, 169, 509, 481, 663, 290, 50, 184, 658, 419, 39, 10, 1]
def arithmeticOrdinalQuartic1031h : List Nat := [383, 328, 82, 519, 396, 706, 151, 421, 756, 987, 996, 684, 856]
def arithmeticOrdinalQuartic1031u : List Nat := [921, 187, 688, 397, 986, 179, 964, 328, 640, 36, 411, 746]
def arithmeticOrdinalQuartic1031v : List Nat := [933, 780, 813, 639, 551, 97, 132, 226, 1008, 669, 596, 247, 941]
def arithmeticOrdinalQuartic1031a : List Nat := [586, 1181, 1065, 2024, 2350, 3325, 2843, 3606, 3966, 5361, 5204, 6129, 6548, 5800, 4435, 4210, 3825, 3583, 2964, 3077, 3434, 2410, 1600, 837, 782]
theorem arithmeticOrdinalQuartic1031 : gate 1031 arithmeticOrdinalQuartic1031f arithmeticOrdinalQuartic1031h arithmeticOrdinalQuartic1031u arithmeticOrdinalQuartic1031v arithmeticOrdinalQuartic1031a = true := by decide
def arithmeticOrdinalQuartic1129f : List Nat := [207, 945, 164, 403, 23, 959, 1044, 229, 120, 333, 498, 542, 86, 1]
def arithmeticOrdinalQuartic1129h : List Nat := [814, 161, 287, 559, 277, 848, 688, 166, 1017, 251, 578, 794, 501]
def arithmeticOrdinalQuartic1129u : List Nat := [949, 842, 442, 521, 798, 831, 53, 159, 625, 878, 179, 521]
def arithmeticOrdinalQuartic1129v : List Nat := [810, 137, 452, 358, 147, 1053, 22, 250, 0, 226, 529, 305, 186]
def arithmeticOrdinalQuartic1129a : List Nat := [758, 1163, 1475, 1685, 1505, 3614, 3697, 2990, 3584, 3556, 5508, 4744, 3730, 3797, 3749, 3657, 2886, 2173, 1611, 1454, 1367, 1053, 809, 306, 83]
theorem arithmeticOrdinalQuartic1129 : gate 1129 arithmeticOrdinalQuartic1129f arithmeticOrdinalQuartic1129h arithmeticOrdinalQuartic1129u arithmeticOrdinalQuartic1129v arithmeticOrdinalQuartic1129a = true := by decide
def starFactoredQuintic1031f : List Nat := [166, 968, 32, 1028, 136, 261, 174, 509, 451, 727]
def starFactoredQuintic1031h : List Nat := [869, 261, 408, 346, 808]
def starFactoredQuintic1031u : List Nat := [474, 637, 757, 157]
def starFactoredQuintic1031v : List Nat := [823, 6, 572, 966, 334, 33, 666, 87, 743]
def starFactoredQuintic1031a : List Nat := [770, 761, 1544, 2466, 2268, 1655, 1972, 1678, 1874, 1485, 1703, 920, 693]
theorem starFactoredQuintic1031 : gate 1031 starFactoredQuintic1031f starFactoredQuintic1031h starFactoredQuintic1031u starFactoredQuintic1031v starFactoredQuintic1031a = true := by decide
def starFactoredQuintic1129f : List Nat := [177, 95, 397, 605, 1069, 990, 293, 70, 1108, 440]
def starFactoredQuintic1129h : List Nat := [500, 25, 1094, 3, 978]
def starFactoredQuintic1129u : List Nat := [929, 566, 380, 704]
def starFactoredQuintic1129v : List Nat := [1044, 368, 1123, 909, 218, 90, 445, 1074, 242]
def starFactoredQuintic1129a : List Nat := [608, 353, 1951, 1626, 3486, 3049, 2860, 2565, 2414, 2249, 1260, 1770, 484]
theorem starFactoredQuintic1129 : gate 1129 starFactoredQuintic1129f starFactoredQuintic1129h starFactoredQuintic1129u starFactoredQuintic1129v starFactoredQuintic1129a = true := by decide
def starFourthRepeat1031f : List Nat := [481, 692, 175, 237, 615, 532, 20, 636, 69, 565, 600, 452, 545, 1]
def starFourthRepeat1031h : List Nat := [687, 636, 690, 914]
def starFourthRepeat1031u : List Nat := [294, 655, 288]
def starFourthRepeat1031v : List Nat := [498, 363, 345, 966, 289, 762, 1023, 773, 7, 528, 1007, 8, 399]
def starFourthRepeat1031a : List Nat := [469, 1052, 1411, 1913, 1716, 2247, 2717, 2255, 2271, 2163, 2236, 1654, 2023, 1617, 427, 354]
theorem starFourthRepeat1031 : gate 1031 starFourthRepeat1031f starFourthRepeat1031h starFourthRepeat1031u starFourthRepeat1031v starFourthRepeat1031a = true := by decide
def starFourthRepeat1129f : List Nat := [348, 863, 694, 54, 596, 723, 205, 145, 843, 428, 981, 640, 153, 1]
def starFourthRepeat1129h : List Nat := [376, 480, 1048, 712]
def starFourthRepeat1129u : List Nat := [744, 665, 461]
def starFourthRepeat1129v : List Nat := [1110, 932, 110, 1, 810, 774, 796, 807, 298, 866, 644, 940, 946]
def starFourthRepeat1129a : List Nat := [599, 1556, 2571, 2409, 1668, 1522, 2151, 2348, 2394, 2504, 2611, 2753, 2737, 2033, 1534, 597]
theorem starFourthRepeat1129 : gate 1129 starFourthRepeat1129f starFourthRepeat1129h starFourthRepeat1129u starFourthRepeat1129v starFourthRepeat1129a = true := by decide
def starLowerReverse1031f : List Nat := [481, 692, 175, 237, 615, 532, 20, 636, 69, 565, 600, 452, 545, 1]
def starLowerReverse1031h : List Nat := [869, 261, 408, 346, 808]
def starLowerReverse1031u : List Nat := [216, 1020, 904, 806]
def starLowerReverse1031v : List Nat := [24, 515, 954, 426, 183, 994, 520, 169, 87, 34, 36, 470, 318]
def starLowerReverse1031a : List Nat := [121, 1061, 2087, 2018, 1889, 2841, 2908, 2163, 1876, 1831, 1780, 1818, 2010, 1710, 1144, 902, 250]
theorem starLowerReverse1031 : gate 1031 starLowerReverse1031f starLowerReverse1031h starLowerReverse1031u starLowerReverse1031v starLowerReverse1031a = true := by decide
def starLowerReverse1129f : List Nat := [348, 863, 694, 54, 596, 723, 205, 145, 843, 428, 981, 640, 153, 1]
def starLowerReverse1129h : List Nat := [500, 25, 1094, 3, 978]
def starLowerReverse1129u : List Nat := [550, 524, 385, 458]
def starLowerReverse1129v : List Nat := [1042, 639, 799, 123, 638, 57, 193, 619, 529, 75, 734, 500, 175]
def starLowerReverse1129a : List Nat := [631, 888, 2235, 1478, 2866, 1643, 2058, 1096, 1829, 1427, 2031, 2103, 2138, 1243, 1119, 496, 152]
theorem starLowerReverse1129 : gate 1129 starLowerReverse1129f starLowerReverse1129h starLowerReverse1129u starLowerReverse1129v starLowerReverse1129a = true := by decide
def starOrdinalQuartic1031f : List Nat := [481, 692, 175, 237, 615, 532, 20, 636, 69, 565, 600, 452, 545, 1]
def starOrdinalQuartic1031h : List Nat := [817, 801, 135, 328, 851, 556, 463, 54, 240, 159, 199, 852, 443]
def starOrdinalQuartic1031u : List Nat := [1, 927, 867, 588, 977, 325, 164, 311, 906, 505, 743, 280]
def starOrdinalQuartic1031v : List Nat := [696, 910, 24, 747, 28, 586, 698, 107, 194, 990, 845, 402, 786]
def starOrdinalQuartic1031a : List Nat := [552, 1695, 1844, 1965, 2681, 3378, 3664, 3139, 3370, 4567, 4847, 5681, 5734, 5498, 4893, 4241, 3446, 3178, 2399, 1944, 2596, 2079, 1363, 971, 338]
theorem starOrdinalQuartic1031 : gate 1031 starOrdinalQuartic1031f starOrdinalQuartic1031h starOrdinalQuartic1031u starOrdinalQuartic1031v starOrdinalQuartic1031a = true := by decide
def starOrdinalQuartic1129f : List Nat := [348, 863, 694, 54, 596, 723, 205, 145, 843, 428, 981, 640, 153, 1]
def starOrdinalQuartic1129h : List Nat := [547, 750, 1067, 265, 686, 971, 1032, 198, 816, 785, 31, 954, 749]
def starOrdinalQuartic1129u : List Nat := [287, 444, 346, 725, 767, 963, 500, 440, 1014, 498, 415, 538]
def starOrdinalQuartic1129v : List Nat := [546, 287, 1073, 826, 29, 532, 1005, 406, 246, 447, 251, 528, 352]
def starOrdinalQuartic1129a : List Nat := [353, 858, 1849, 2287, 3152, 3717, 4375, 5025, 5823, 5717, 5918, 7202, 6764, 6650, 6464, 5309, 4425, 4241, 3690, 2734, 2154, 1539, 984, 721, 234]
theorem starOrdinalQuartic1129 : gate 1129 starOrdinalQuartic1129f starOrdinalQuartic1129h starOrdinalQuartic1129u starOrdinalQuartic1129v starOrdinalQuartic1129a = true := by decide
end RKCert.Portable.SDIRK8EightDistinctOrdinaryRepeatedSilentEighth
end
