module

public import Init

/-! At seven ordinary clocks a late ordinary copy of silent eighth cannot have disjoint early and terminal pegs. -/
@[expose] public section
namespace RKCert.Portable.SDIRK8SevenOrdinaryLateCopyDisjointEnds
set_option maxRecDepth 50000
def pack (a : List Nat) : Nat := a.foldr (fun x y => x + (2^32)*y) 0
def gate (p : Nat) (f h u v a : List Nat) : Bool :=
  decide (f.length ≤ 52 ∧ h.length ≤ 52 ∧ u.length ≤ 52 ∧ v.length ≤ 52 ∧ a.length ≤ 104) &&
  [f,h,u,v].all (fun z => z.all (fun n => decide (n<p))) &&
  a.all (fun n => decide (1+p*n < 2^32)) && decide (104*(p-1)^2 < 2^32) &&
  pack f * pack u + pack h * pack v == 1 + p * pack a
def arithmeticHeadAt1031Fullf : List Nat := [886, 454, 341, 310, 600, 962, 51, 9, 401, 720, 263, 83, 1024, 416, 1007, 833, 319, 521, 665, 153, 831, 522, 596, 911, 245, 650, 2, 948, 819, 942, 830, 405, 275, 9, 331, 410, 682, 47, 1027, 802, 359, 955, 455, 268, 575, 445, 381, 888, 308, 952, 1]
def arithmeticHeadAt1031Fullh : List Nat := [431, 697, 914, 290, 781, 11, 71, 192, 669, 201, 211, 25, 603, 313, 434, 851, 63, 5, 810, 1021, 601, 984, 757, 471, 112, 566, 402, 260, 561, 616, 84, 727, 11, 645, 290, 292, 91, 592, 593, 951, 457, 983, 681, 91, 688, 764, 205, 997, 271, 938]
def arithmeticHeadAt1031Fullu : List Nat := [573, 931, 897, 414, 635, 582, 257, 709, 680, 529, 684, 333, 988, 405, 788, 371, 988, 325, 201, 47, 460, 436, 85, 374, 430, 472, 213, 712, 457, 291, 536, 57, 516, 208, 104, 185, 641, 291, 1008, 398, 594, 709, 39, 768, 641, 218, 448, 305, 704]
def arithmeticHeadAt1031Fullv : List Nat := [731, 312, 571, 88, 1016, 6, 664, 643, 447, 492, 455, 206, 369, 400, 662, 497, 114, 603, 83, 127, 805, 726, 49, 789, 887, 741, 461, 325, 405, 163, 953, 215, 715, 21, 162, 666, 457, 356, 578, 647, 56, 221, 537, 1017, 753, 897, 869, 555, 254, 63]
def arithmeticHeadAt1031Fulla : List Nat := [798, 1677, 2468, 2136, 3270, 3435, 3924, 3474, 4742, 4525, 5402, 4614, 6321, 5993, 7553, 7685, 8997, 8436, 8323, 9352, 8894, 11164, 11518, 11065, 12074, 13966, 12533, 13489, 14652, 15325, 14904, 14289, 16307, 15005, 14116, 15799, 15489, 16168, 17017, 19367, 18136, 19500, 19620, 21413, 20679, 22512, 22212, 21821, 23485, 22203, 22476, 22374, 20828, 21620, 19802, 19931, 19590, 19410, 19162, 18527, 16739, 19057, 16592, 17633, 16489, 17255, 16205, 14652, 15482, 13844, 13251, 12759, 12230, 11547, 11727, 10313, 10864, 10889, 8199, 9987, 7774, 7926, 8453, 8114, 8786, 8542, 7396, 7475, 6175, 5080, 5296, 4186, 4528, 3562, 2537, 2306, 1125, 898, 58]
theorem arithmeticHeadAt1031Full : gate 1031 arithmeticHeadAt1031Fullf arithmeticHeadAt1031Fullh arithmeticHeadAt1031Fullu arithmeticHeadAt1031Fullv arithmeticHeadAt1031Fulla = true := by decide
def arithmeticHeadAt1031Singularf : List Nat := [828, 745, 682, 819, 895, 832, 682, 1018, 810, 983]
def arithmeticHeadAt1031Singularh : List Nat := [643, 809, 1024, 1010, 1014, 785, 349, 900, 1010, 36]
def arithmeticHeadAt1031Singularu : List Nat := [992, 769, 828, 424, 764, 441, 965, 370, 731]
def arithmeticHeadAt1031Singularv : List Nat := [977, 962, 56, 691, 236, 215, 241, 824, 631]
def arithmeticHeadAt1031Singulara : List Nat := [1406, 2701, 3637, 4623, 5588, 6063, 6280, 7466, 8999, 8387, 6885, 6419, 4784, 4051, 3204, 3299, 1574, 719]
theorem arithmeticHeadAt1031Singular : gate 1031 arithmeticHeadAt1031Singularf arithmeticHeadAt1031Singularh arithmeticHeadAt1031Singularu arithmeticHeadAt1031Singularv arithmeticHeadAt1031Singulara = true := by decide
def arithmeticHeadAt1129Fullf : List Nat := [1044, 914, 380, 252, 320, 45, 329, 1106, 868, 717, 484, 708, 487, 22, 487, 1021, 778, 101, 660, 781, 709, 388, 1090, 479, 235, 515, 72, 736, 337, 65, 1023, 137, 404, 744, 1089, 259, 980, 1017, 180, 825, 5, 1119, 410, 536, 71, 190, 67, 1107, 957, 925, 1]
def arithmeticHeadAt1129Fullh : List Nat := [815, 116, 1079, 836, 322, 73, 815, 133, 776, 827, 328, 252, 725, 609, 97, 444, 314, 132, 250, 1032, 467, 131, 412, 78, 685, 1125, 179, 969, 540, 695, 999, 928, 544, 606, 796, 177, 238, 765, 1107, 528, 301, 521, 73, 267, 232, 72, 758, 178, 115, 259]
def arithmeticHeadAt1129Fullu : List Nat := [269, 1109, 795, 460, 971, 116, 814, 734, 263, 427, 276, 140, 541, 208, 692, 442, 366, 731, 784, 751, 367, 397, 817, 185, 1053, 609, 131, 670, 765, 670, 593, 230, 769, 937, 1022, 382, 280, 324, 533, 244, 874, 170, 223, 363, 770, 128, 412, 104, 251]
def arithmeticHeadAt1129Fullv : List Nat := [71, 376, 435, 32, 857, 587, 17, 423, 434, 710, 835, 591, 190, 960, 131, 461, 605, 750, 998, 612, 170, 440, 64, 135, 927, 279, 199, 712, 536, 1041, 16, 492, 450, 177, 527, 735, 912, 742, 648, 323, 1082, 437, 151, 751, 401, 214, 211, 13, 248, 897]
def arithmeticHeadAt1129Fulla : List Nat := [300, 1522, 2144, 1982, 3198, 2527, 2739, 4162, 4417, 4626, 5917, 5908, 6070, 7618, 6443, 7439, 8298, 8773, 9019, 10276, 10007, 10856, 10821, 11161, 12222, 11883, 13128, 12385, 13415, 15392, 13745, 15245, 15472, 15810, 18129, 18101, 18656, 20310, 20501, 19780, 23007, 20985, 21913, 23515, 22249, 21028, 21651, 21730, 23547, 23796, 21192, 23136, 20996, 19993, 20552, 21151, 20037, 17662, 18031, 17929, 16326, 16990, 17308, 16087, 15482, 16838, 15703, 15483, 14861, 12996, 13711, 12729, 10955, 12277, 12051, 10470, 10346, 9859, 8541, 7891, 7657, 8541, 6827, 6076, 4124, 4302, 4036, 4590, 2586, 3015, 1912, 1899, 1786, 1548, 868, 1363, 468, 354, 206]
theorem arithmeticHeadAt1129Full : gate 1129 arithmeticHeadAt1129Fullf arithmeticHeadAt1129Fullh arithmeticHeadAt1129Fullu arithmeticHeadAt1129Fullv arithmeticHeadAt1129Fulla = true := by decide
def arithmeticHeadAt1129Singularf : List Nat := [631, 174, 1069, 231, 1118, 102, 337, 188, 636, 1128]
def arithmeticHeadAt1129Singularh : List Nat := [756, 517, 495, 933, 627, 708, 808, 103, 148, 283]
def arithmeticHeadAt1129Singularu : List Nat := [728, 1071, 931, 124, 563, 829, 745, 1057, 384]
def arithmeticHeadAt1129Singularv : List Nat := [944, 881, 215, 792, 816, 391, 1109, 752, 512]
def arithmeticHeadAt1129Singulara : List Nat := [1039, 1733, 2336, 3171, 4411, 4226, 5620, 5402, 5492, 6755, 5788, 4582, 3168, 2720, 2217, 1827, 1528, 512]
theorem arithmeticHeadAt1129Singular : gate 1129 arithmeticHeadAt1129Singularf arithmeticHeadAt1129Singularh arithmeticHeadAt1129Singularu arithmeticHeadAt1129Singularv arithmeticHeadAt1129Singulara = true := by decide
def arithmeticTailAt1031Fullf : List Nat := [295, 673, 483, 976, 546, 200, 950, 573, 978, 672, 804, 956, 621, 383, 1004, 593, 294, 44, 190, 965, 2, 79, 234, 1026, 927, 767, 221, 107, 422, 335, 695, 582, 623, 865, 683, 707, 236, 1011, 950, 457, 373, 27, 520, 365, 670, 752, 1]
def arithmeticTailAt1031Fullh : List Nat := [411, 965, 695, 837, 200, 116, 552, 105, 69, 67, 362, 251, 832, 612, 121, 659, 882, 255, 669, 231, 60, 632, 240, 274, 206, 1017, 812, 180, 240, 999, 984, 896, 495, 265, 318, 858, 759, 877, 897, 850, 635, 902, 1006, 793, 601, 880]
def arithmeticTailAt1031Fullu : List Nat := [26, 239, 1021, 141, 780, 729, 542, 794, 91, 907, 875, 609, 769, 764, 777, 242, 548, 695, 549, 145, 747, 363, 336, 202, 1022, 706, 287, 268, 752, 837, 181, 578, 718, 544, 967, 362, 513, 562, 477, 516, 705, 725, 767, 539, 602]
def arithmeticTailAt1031Fullv : List Nat := [912, 276, 621, 800, 547, 967, 1006, 104, 107, 570, 936, 941, 587, 489, 854, 617, 163, 856, 171, 916, 179, 707, 189, 182, 930, 633, 603, 791, 255, 504, 390, 220, 471, 830, 996, 561, 759, 50, 364, 870, 668, 227, 103, 281, 258, 400]
def arithmeticTailAt1031Fulla : List Nat := [371, 1049, 1581, 2670, 2820, 3979, 4705, 4713, 5248, 4715, 6128, 6739, 8846, 9491, 8840, 10781, 11544, 11318, 12102, 11072, 12271, 13522, 11811, 12454, 13088, 14598, 15208, 15976, 16068, 16047, 17111, 17428, 18301, 17459, 19176, 22915, 22414, 22743, 21129, 24568, 26113, 25046, 27116, 26665, 26926, 27063, 26716, 27240, 26742, 25261, 25064, 24351, 23292, 21574, 22144, 22122, 20801, 19751, 18660, 18019, 16465, 16569, 17225, 16159, 16409, 16132, 15758, 14222, 14021, 14762, 13419, 12984, 11917, 11242, 11531, 10660, 10326, 9669, 8846, 7919, 6527, 6250, 4983, 4158, 3852, 3073, 2594, 1964, 1483, 893, 342]
theorem arithmeticTailAt1031Full : gate 1031 arithmeticTailAt1031Fullf arithmeticTailAt1031Fullh arithmeticTailAt1031Fullu arithmeticTailAt1031Fullv arithmeticTailAt1031Fulla = true := by decide
def arithmeticTailAt1031Singularf : List Nat := [982, 55, 494, 303, 241, 187, 943, 23, 524]
def arithmeticTailAt1031Singularh : List Nat := [881, 336, 63, 531, 200, 56, 150, 401, 507]
def arithmeticTailAt1031Singularu : List Nat := [837, 848, 222, 2, 889, 893, 713, 314]
def arithmeticTailAt1031Singularv : List Nat := [29, 1009, 724, 767, 877, 578, 62, 314]
def arithmeticTailAt1031Singulara : List Nat := [822, 1724, 1607, 1634, 2967, 2711, 3014, 2983, 2604, 2268, 2334, 1907, 1863, 1111, 522, 314]
theorem arithmeticTailAt1031Singular : gate 1031 arithmeticTailAt1031Singularf arithmeticTailAt1031Singularh arithmeticTailAt1031Singularu arithmeticTailAt1031Singularv arithmeticTailAt1031Singulara = true := by decide
def arithmeticTailAt1129Fullf : List Nat := [927, 1037, 240, 241, 577, 300, 22, 1004, 203, 182, 446, 617, 494, 281, 126, 889, 352, 684, 563, 708, 581, 782, 365, 2, 821, 770, 914, 94, 452, 1010, 140, 1001, 1084, 30, 900, 564, 121, 583, 223, 694, 928, 588, 195, 337, 360, 920, 1]
def arithmeticTailAt1129Fullh : List Nat := [952, 925, 304, 719, 358, 294, 1125, 648, 847, 744, 824, 1123, 384, 1114, 777, 898, 213, 749, 437, 846, 1044, 443, 326, 350, 417, 913, 497, 1093, 214, 288, 890, 258, 896, 195, 37, 74, 845, 149, 211, 374, 491, 49, 331, 466, 43, 415]
def arithmeticTailAt1129Fullu : List Nat := [498, 946, 925, 1037, 709, 1098, 926, 757, 1045, 565, 30, 85, 1066, 382, 139, 541, 519, 255, 1094, 104, 689, 12, 448, 240, 733, 4, 1117, 25, 1012, 254, 309, 35, 412, 797, 18, 393, 237, 983, 342, 300, 684, 925, 1076, 563, 885]
def arithmeticTailAt1129Fullv : List Nat := [280, 10, 452, 439, 91, 690, 1053, 153, 523, 413, 879, 292, 922, 745, 681, 627, 727, 419, 245, 387, 1128, 31, 374, 654, 607, 505, 1021, 114, 269, 563, 279, 624, 19, 1003, 116, 907, 798, 572, 1111, 829, 863, 375, 770, 1116, 786, 746]
def arithmeticTailAt1129Fulla : List Nat := [645, 1472, 2199, 2930, 2841, 3725, 5057, 4757, 5670, 6245, 5868, 6093, 8165, 9160, 8173, 9296, 11002, 10321, 10992, 12854, 13389, 12833, 13175, 15011, 14070, 15663, 16320, 17178, 15330, 17455, 17286, 17457, 17944, 20890, 18484, 19616, 19582, 22148, 20350, 22047, 21901, 22783, 23268, 24053, 25927, 24101, 24503, 22626, 23047, 22106, 22057, 20466, 21778, 20045, 18042, 18354, 17763, 17702, 17622, 15535, 15217, 14357, 14627, 14927, 11780, 13755, 11155, 11722, 11426, 11803, 9690, 9836, 9015, 8863, 7767, 7659, 7139, 5701, 6285, 4819, 5023, 5350, 4819, 4131, 3301, 3067, 2309, 2190, 1490, 1039, 275]
theorem arithmeticTailAt1129Full : gate 1129 arithmeticTailAt1129Fullf arithmeticTailAt1129Fullh arithmeticTailAt1129Fullu arithmeticTailAt1129Fullv arithmeticTailAt1129Fulla = true := by decide
def arithmeticTailAt1129Singularf : List Nat := [821, 1057, 508, 809, 695, 169, 875, 287, 768]
def arithmeticTailAt1129Singularh : List Nat := [40, 916, 607, 427, 407, 329, 212, 171, 361]
def arithmeticTailAt1129Singularu : List Nat := [60, 1111, 1072, 501, 657, 218, 1014, 427]
def arithmeticTailAt1129Singularv : List Nat := [208, 1077, 301, 91, 644, 247, 613, 427]
def arithmeticTailAt1129Singulara : List Nat := [51, 1071, 2843, 2816, 3003, 3603, 3533, 4417, 3960, 3713, 3014, 1597, 1835, 989, 1059, 427]
theorem arithmeticTailAt1129Singular : gate 1129 arithmeticTailAt1129Singularf arithmeticTailAt1129Singularh arithmeticTailAt1129Singularu arithmeticTailAt1129Singularv arithmeticTailAt1129Singulara = true := by decide
def starHeadAt1031Fullf : List Nat := [177, 579, 700, 283, 535, 668, 712, 739, 542, 545, 716, 744, 34, 57, 438, 207, 1019, 72, 119, 222, 485, 782, 255, 119, 8, 843, 796, 61, 205, 808, 540, 270, 178, 136, 1]
def starHeadAt1031Fullh : List Nat := [436, 1026, 404, 155, 561, 696, 499, 604, 340, 377, 240, 156, 531, 192, 408, 935, 624, 460, 111, 481, 175, 830, 907, 887, 230, 155, 1006, 649, 30, 382, 485, 770, 573, 336]
def starHeadAt1031Fullu : List Nat := [430, 428, 572, 860, 243, 87, 631, 850, 498, 662, 677, 802, 702, 130, 836, 839, 4, 203, 303, 863, 68, 170, 19, 669, 577, 503, 660, 200, 250, 1023, 842, 709, 226]
def starHeadAt1031Fullv : List Nat := [69, 890, 418, 280, 531, 854, 0, 965, 855, 930, 701, 267, 971, 292, 80, 713, 508, 841, 704, 192, 913, 472, 737, 85, 378, 322, 571, 98, 776, 496, 479, 92, 871, 926]
def starHeadAt1031Fulla : List Nat := [103, 760, 1720, 1771, 2092, 2986, 3391, 3775, 5301, 5947, 6232, 6566, 7075, 8000, 7659, 7353, 9619, 9953, 9093, 9637, 9706, 10205, 11180, 11329, 11732, 11596, 11846, 12694, 13110, 12977, 14426, 15380, 15227, 16045, 15680, 15223, 14234, 13576, 12834, 13460, 13120, 11343, 9344, 9533, 9936, 9138, 7465, 8245, 8037, 7469, 6645, 6897, 6256, 5130, 5746, 6179, 4754, 3428, 3655, 4223, 3081, 2258, 1834, 1587, 1339, 829, 302]
theorem starHeadAt1031Full : gate 1031 starHeadAt1031Fullf starHeadAt1031Fullh starHeadAt1031Fullu starHeadAt1031Fullv starHeadAt1031Fulla = true := by decide
def starHeadAt1031Singularf : List Nat := [169, 979, 601, 465, 56, 681, 797, 320, 11, 735]
def starHeadAt1031Singularh : List Nat := [560, 569, 472, 550, 349, 606, 1005, 793, 869, 222]
def starHeadAt1031Singularu : List Nat := [839, 947, 632, 32, 988, 1026, 29, 318, 637]
def starHeadAt1031Singularv : List Nat := [428, 530, 710, 901, 826, 643, 706, 989, 162]
def starHeadAt1031Singulara : List Nat := [370, 1476, 2366, 2888, 2732, 4043, 5444, 5765, 5322, 5926, 6079, 4885, 3328, 3713, 2975, 1332, 583, 489]
theorem starHeadAt1031Singular : gate 1031 starHeadAt1031Singularf starHeadAt1031Singularh starHeadAt1031Singularu starHeadAt1031Singularv starHeadAt1031Singulara = true := by decide
def starHeadAt1129Fullf : List Nat := [1065, 251, 398, 346, 583, 507, 960, 1072, 759, 576, 939, 627, 1, 292, 631, 1058, 451, 804, 36, 224, 464, 200, 376, 837, 994, 665, 799, 607, 861, 741, 967, 647, 735, 502, 1]
def starHeadAt1129Fullh : List Nat := [687, 518, 312, 989, 745, 68, 60, 396, 625, 963, 1087, 1113, 856, 1056, 702, 1072, 307, 611, 562, 462, 842, 761, 914, 880, 1057, 355, 494, 657, 1006, 503, 319, 582, 1, 1030]
def starHeadAt1129Fullu : List Nat := [729, 573, 435, 894, 942, 512, 447, 557, 1017, 524, 288, 762, 333, 234, 1048, 888, 826, 833, 355, 593, 443, 738, 233, 987, 127, 1089, 673, 299, 762, 199, 482, 231, 874]
def starHeadAt1129Fullv : List Nat := [791, 622, 906, 761, 151, 1005, 966, 628, 145, 550, 915, 39, 700, 25, 115, 594, 850, 705, 824, 425, 1009, 31, 243, 255, 345, 677, 641, 368, 27, 923, 568, 307, 442, 1058]
def starHeadAt1129Fulla : List Nat := [1169, 1444, 1850, 3109, 3551, 3907, 4678, 5033, 6063, 7142, 8385, 8676, 8691, 9691, 10789, 11903, 11883, 12562, 13363, 13579, 14437, 14555, 14122, 15974, 15801, 17506, 17347, 18567, 19279, 20581, 21071, 20759, 21094, 21930, 20446, 18982, 19429, 17526, 18471, 17405, 18116, 15638, 15635, 15413, 13662, 13579, 12789, 12661, 11684, 11083, 9384, 9567, 8395, 9417, 7575, 7399, 6925, 6176, 5425, 4171, 4093, 3061, 2881, 1911, 1498, 793, 966]
theorem starHeadAt1129Full : gate 1129 starHeadAt1129Fullf starHeadAt1129Fullh starHeadAt1129Fullu starHeadAt1129Fullv starHeadAt1129Fulla = true := by decide
def starHeadAt1129Singularf : List Nat := [779, 550, 603, 847, 115, 727, 476, 119, 79, 626]
def starHeadAt1129Singularh : List Nat := [390, 206, 790, 486, 37, 645, 197, 174, 1009, 95]
def starHeadAt1129Singularu : List Nat := [783, 674, 600, 726, 1042, 689, 270, 12, 448]
def starHeadAt1129Singularv : List Nat := [474, 194, 693, 1112, 520, 92, 663, 909, 221]
def starHeadAt1129Singulara : List Nat := [704, 1000, 1767, 2591, 2945, 3874, 3753, 3379, 3901, 3795, 3169, 2947, 1930, 1461, 1370, 1100, 312, 267]
theorem starHeadAt1129Singular : gate 1129 starHeadAt1129Singularf starHeadAt1129Singularh starHeadAt1129Singularu starHeadAt1129Singularv starHeadAt1129Singulara = true := by decide
def starTailAt1031Fullf : List Nat := [845, 926, 876, 625, 661, 495, 600, 372, 358, 649, 355, 48, 336, 196, 891, 198, 782, 997, 134, 651, 52, 472, 661, 1013, 577, 855, 230, 764, 899, 41, 683, 1]
def starTailAt1031Fullh : List Nat := [433, 227, 983, 349, 710, 808, 306, 760, 830, 640, 525, 942, 460, 791, 567, 119, 993, 277, 485, 820, 167, 418, 649, 26, 656, 261, 332, 848, 286, 736, 180]
def starTailAt1031Fullu : List Nat := [505, 217, 220, 469, 428, 837, 31, 994, 967, 612, 717, 944, 454, 695, 647, 141, 712, 589, 106, 866, 739, 812, 126, 735, 111, 377, 825, 615, 514, 734]
def starTailAt1031Fullv : List Nat := [686, 37, 906, 287, 590, 1002, 557, 100, 959, 628, 807, 812, 232, 954, 462, 393, 246, 833, 683, 75, 205, 796, 361, 48, 538, 748, 181, 538, 987, 60, 878]
def starTailAt1031Fulla : List Nat := [702, 798, 1847, 1660, 3074, 3678, 3935, 5272, 5875, 6841, 7871, 8336, 8667, 10372, 9793, 10107, 11050, 11378, 11515, 12463, 11838, 14156, 13803, 13180, 15158, 13947, 15396, 16364, 15882, 17452, 17940, 15432, 17058, 15979, 14213, 16091, 13165, 13885, 12812, 11373, 10956, 10340, 9697, 9423, 9442, 7114, 8123, 6469, 6048, 6105, 5269, 5255, 4431, 3638, 4000, 2826, 2585, 2606, 829, 1124, 154]
theorem starTailAt1031Full : gate 1031 starTailAt1031Fullf starTailAt1031Fullh starTailAt1031Fullu starTailAt1031Fullv starTailAt1031Fulla = true := by decide
def starTailAt1031Singularf : List Nat := [18, 1002, 803, 111, 147, 653, 362, 906, 524]
def starTailAt1031Singularh : List Nat := [215, 747, 475, 452, 677, 85, 421, 193, 507]
def starTailAt1031Singularu : List Nat := [412, 538, 710, 307, 517, 457, 1000, 464]
def starTailAt1031Singularv : List Nat := [493, 609, 266, 608, 629, 908, 588, 464]
def starTailAt1031Singulara : List Nat := [110, 894, 1580, 1975, 2262, 2646, 3247, 4415, 4412, 3584, 2460, 2611, 2067, 2020, 1292, 464]
theorem starTailAt1031Singular : gate 1031 starTailAt1031Singularf starTailAt1031Singularh starTailAt1031Singularu starTailAt1031Singularv starTailAt1031Singulara = true := by decide
def starTailAt1129Fullf : List Nat := [116, 591, 934, 767, 601, 535, 313, 341, 351, 782, 62, 167, 830, 424, 853, 776, 102, 1100, 58, 244, 1084, 937, 283, 309, 1054, 182, 955, 866, 1017, 1121, 142, 1]
def starTailAt1129Fullh : List Nat := [378, 929, 331, 432, 521, 72, 359, 1069, 414, 808, 677, 534, 991, 366, 101, 456, 1041, 186, 531, 664, 667, 170, 81, 1112, 462, 364, 621, 6, 930, 697, 80]
def starTailAt1129Fullu : List Nat := [151, 1048, 270, 901, 833, 557, 847, 257, 452, 641, 731, 442, 195, 1045, 960, 930, 1000, 1054, 690, 969, 1043, 219, 1074, 495, 67, 869, 232, 1081, 554, 302]
def starTailAt1129Fullv : List Nat := [781, 653, 527, 847, 437, 68, 414, 924, 1044, 795, 955, 941, 878, 1012, 125, 133, 663, 1094, 60, 501, 642, 271, 684, 62, 103, 81, 92, 854, 313, 385, 1097]
def starTailAt1129Fulla : List Nat := [277, 1048, 1644, 2411, 3181, 3235, 3542, 4649, 5154, 5724, 6894, 6827, 7687, 8364, 8335, 9658, 10430, 11262, 13311, 12763, 13984, 13674, 13722, 15338, 14673, 14685, 15210, 16111, 17190, 18606, 18320, 18224, 16882, 15342, 15839, 14146, 15273, 15357, 12102, 14094, 13208, 11299, 12454, 10593, 9043, 9723, 9465, 7011, 7423, 6335, 5262, 5019, 3408, 4320, 3310, 3327, 3231, 1535, 1534, 743, 78]
theorem starTailAt1129Full : gate 1129 starTailAt1129Fullf starTailAt1129Fullh starTailAt1129Fullu starTailAt1129Fullv starTailAt1129Fulla = true := by decide
def starTailAt1129Singularf : List Nat := [633, 948, 118, 420, 1049, 721, 486, 664, 768]
def starTailAt1129Singularh : List Nat := [1056, 837, 884, 177, 189, 580, 416, 484, 361]
def starTailAt1129Singularu : List Nat := [387, 319, 763, 201, 442, 859, 402, 973]
def starTailAt1129Singularv : List Nat := [309, 153, 1059, 418, 207, 190, 945, 973]
def starTailAt1129Singulara : List Nat := [506, 876, 2082, 2275, 2383, 2710, 3769, 4771, 4792, 3789, 3114, 2868, 2596, 2064, 1565, 973]
theorem starTailAt1129Singular : gate 1129 starTailAt1129Singularf starTailAt1129Singularh starTailAt1129Singularu starTailAt1129Singularv starTailAt1129Singulara = true := by decide
end RKCert.Portable.SDIRK8SevenOrdinaryLateCopyDisjointEnds
end
