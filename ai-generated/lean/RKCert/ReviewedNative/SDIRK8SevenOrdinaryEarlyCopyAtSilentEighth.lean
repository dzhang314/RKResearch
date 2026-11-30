module

public import Init

/-! At seven ordinary clocks, the ordinarily silent eighth cannot share the actual fourth or fifth. -/
@[expose] public section
namespace RKCert.Portable.SDIRK8SevenOrdinaryEarlyCopyAtSilentEighth
set_option maxRecDepth 50000
def pack (a : List Nat) : Nat := a.foldr (fun x y => x + (2^32)*y) 0
def gate (p : Nat) (f h u v a : List Nat) : Bool :=
  decide (f.length ≤ 24 ∧ h.length ≤ 24 ∧ u.length ≤ 24 ∧ v.length ≤ 24 ∧ a.length ≤ 48) &&
  [f,h,u,v].all (fun z => z.all (fun n => decide (n<p))) &&
  a.all (fun n => decide (1+p*n < 2^32)) && decide (48*(p-1)^2 < 2^32) &&
  pack f * pack u + pack h * pack v == 1 + p * pack a
def arithmeticStage4At1031Floorf : List Nat := [920, 894, 222, 1]
def arithmeticStage4At1031Floorh : List Nat := [475, 469, 585]
def arithmeticStage4At1031Flooru : List Nat := [126, 474]
def arithmeticStage4At1031Floorv : List Nat := [622, 959, 861]
def arithmeticStage4At1031Floora : List Nat := [399, 1257, 1624, 1038, 489]
theorem arithmeticStage4At1031Floor : gate 1031 arithmeticStage4At1031Floorf arithmeticStage4At1031Floorh arithmeticStage4At1031Flooru arithmeticStage4At1031Floorv arithmeticStage4At1031Floora = true := by decide
def arithmeticStage4At1129Floorf : List Nat := [76, 355, 686, 1]
def arithmeticStage4At1129Floorh : List Nat := [882, 905, 964]
def arithmeticStage4At1129Flooru : List Nat := [199, 57]
def arithmeticStage4At1129Floorv : List Nat := [724, 520, 493]
def arithmeticStage4At1129Floora : List Nat := [579, 1053, 1559, 874, 421]
theorem arithmeticStage4At1129Floor : gate 1129 arithmeticStage4At1129Floorf arithmeticStage4At1129Floorh arithmeticStage4At1129Flooru arithmeticStage4At1129Floorv arithmeticStage4At1129Floora = true := by decide
def arithmeticStage5At1031Floorf : List Nat := [377, 562, 718, 98, 195, 377, 1012, 1028, 434, 1018, 701, 997, 439, 889, 951, 502, 425, 828, 790, 872, 674, 1]
def arithmeticStage5At1031Floorh : List Nat := [797, 229, 287, 141, 996, 971, 692, 507, 766, 58, 666, 369, 795, 294, 57, 112, 354, 166, 559, 520, 653]
def arithmeticStage5At1031Flooru : List Nat := [853, 1007, 671, 430, 938, 27, 735, 806, 160, 197, 158, 618, 978, 107, 494, 862, 828, 192, 462, 974]
def arithmeticStage5At1031Floorv : List Nat := [731, 95, 449, 108, 374, 681, 542, 628, 416, 261, 111, 394, 454, 420, 575, 812, 614, 487, 487, 550, 679]
def arithmeticStage5At1031Floora : List Nat := [877, 1069, 1960, 1615, 2459, 2868, 4013, 4766, 5428, 5454, 6334, 6846, 7878, 8602, 8166, 8542, 8938, 10078, 10957, 11064, 12192, 11559, 10101, 10019, 10123, 10446, 9165, 7430, 6839, 6384, 6205, 5436, 5415, 4556, 3955, 3613, 3061, 2225, 2080, 1328, 431]
theorem arithmeticStage5At1031Floor : gate 1031 arithmeticStage5At1031Floorf arithmeticStage5At1031Floorh arithmeticStage5At1031Flooru arithmeticStage5At1031Floorv arithmeticStage5At1031Floora = true := by decide
def arithmeticStage5At1031Projectionf : List Nat := [884, 430, 229, 536, 258, 720, 656, 514, 299, 281, 532, 340]
def arithmeticStage5At1031Projectionh : List Nat := [611, 1006, 80, 600, 695, 641, 752, 445, 410, 260, 870, 736, 994]
def arithmeticStage5At1031Projectionu : List Nat := [610, 524, 340, 145, 322, 89, 297, 972, 334, 556, 161, 299]
def arithmeticStage5At1031Projectionv : List Nat := [329, 478, 637, 618, 183, 419, 64, 33, 419, 717, 184]
def arithmeticStage5At1031Projectiona : List Nat := [718, 1308, 1515, 1916, 2098, 2349, 3065, 3580, 3479, 4082, 4135, 3865, 4313, 4142, 3836, 3150, 2281, 2070, 1533, 1510, 1419, 1030, 276]
theorem arithmeticStage5At1031Projection : gate 1031 arithmeticStage5At1031Projectionf arithmeticStage5At1031Projectionh arithmeticStage5At1031Projectionu arithmeticStage5At1031Projectionv arithmeticStage5At1031Projectiona = true := by decide
def arithmeticStage5At1129Floorf : List Nat := [200, 264, 924, 197, 830, 683, 790, 566, 639, 19, 794, 954, 207, 27, 1118, 1083, 1090, 136, 890, 967, 653, 1]
def arithmeticStage5At1129Floorh : List Nat := [210, 133, 809, 972, 496, 105, 486, 610, 267, 982, 437, 545, 139, 1121, 827, 1107, 978, 799, 489, 935, 965]
def arithmeticStage5At1129Flooru : List Nat := [1072, 568, 851, 499, 1048, 108, 1040, 790, 323, 758, 97, 108, 67, 1079, 471, 827, 484, 108, 443, 449]
def arithmeticStage5At1129Floorv : List Nat := [436, 61, 981, 11, 52, 822, 938, 1080, 481, 661, 956, 691, 890, 891, 106, 716, 621, 783, 87, 839, 106]
def arithmeticStage5At1129Floora : List Nat := [271, 414, 1663, 1476, 2844, 2966, 3816, 3774, 5850, 5922, 6156, 7294, 6768, 7471, 8634, 10460, 10314, 10792, 11778, 12881, 13770, 13068, 13014, 11625, 11213, 11101, 10731, 9026, 8549, 8507, 7411, 6322, 6721, 5794, 4717, 3823, 2679, 1976, 1456, 1065, 91]
theorem arithmeticStage5At1129Floor : gate 1129 arithmeticStage5At1129Floorf arithmeticStage5At1129Floorh arithmeticStage5At1129Flooru arithmeticStage5At1129Floorv arithmeticStage5At1129Floora = true := by decide
def arithmeticStage5At1129Projectionf : List Nat := [517, 1068, 429, 462, 1069, 634, 972, 943, 1035, 1012, 472, 678]
def arithmeticStage5At1129Projectionh : List Nat := [428, 845, 833, 806, 834, 85, 671, 843, 1070, 1108, 7, 717, 563]
def arithmeticStage5At1129Projectionu : List Nat := [961, 107, 1082, 1099, 994, 154, 379, 946, 237, 328, 801, 429]
def arithmeticStage5At1129Projectionv : List Nat := [960, 650, 22, 522, 726, 900, 482, 587, 29, 795, 849]
def arithmeticStage5At1129Projectiona : List Nat := [804, 1923, 2165, 3340, 4715, 4350, 5459, 7056, 8103, 8107, 8130, 9766, 8778, 8018, 6503, 5519, 5159, 4349, 4252, 2540, 1441, 1596, 681]
theorem arithmeticStage5At1129Projection : gate 1129 arithmeticStage5At1129Projectionf arithmeticStage5At1129Projectionh arithmeticStage5At1129Projectionu arithmeticStage5At1129Projectionv arithmeticStage5At1129Projectiona = true := by decide
def starStage4At1031Floorf : List Nat := [498, 303, 157, 1]
def starStage4At1031Floorh : List Nat := [678, 427, 119]
def starStage4At1031Flooru : List Nat := [53, 945]
def starStage4At1031Floorv : List Nat := [729, 511, 174]
def starStage4At1031Floora : List Nat := [505, 1110, 696, 275, 21]
theorem starStage4At1031Floor : gate 1031 starStage4At1031Floorf starStage4At1031Floorh starStage4At1031Flooru starStage4At1031Floorv starStage4At1031Floora = true := by decide
def starStage4At1129Floorf : List Nat := [55, 753, 821, 1]
def starStage4At1129Floorh : List Nat := [287, 448, 272]
def starStage4At1129Flooru : List Nat := [301, 453]
def starStage4At1129Floorv : List Nat := [615, 508, 650]
def starStage4At1129Floora : List Nat := [171, 596, 1036, 710, 157]
theorem starStage4At1129Floor : gate 1129 starStage4At1129Floorf starStage4At1129Floorh starStage4At1129Flooru starStage4At1129Floorv starStage4At1129Floora = true := by decide
def starStage5At1031Floorf : List Nat := [487, 299, 894, 957, 810, 214, 333, 667, 200, 120, 556, 798, 35, 539, 725, 92, 430, 1]
def starStage5At1031Floorh : List Nat := [705, 983, 449, 465, 6, 433, 911, 680, 42, 382, 297, 537, 317, 168, 918, 341, 321]
def starStage5At1031Flooru : List Nat := [628, 610, 584, 701, 211, 409, 850, 425, 267, 279, 191, 741, 244, 717, 202, 511]
def starStage5At1031Floorv : List Nat := [663, 327, 88, 407, 894, 5, 542, 502, 724, 427, 331, 729, 919, 75, 515, 951, 159]
def starStage5At1031Floora : List Nat := [750, 1326, 1658, 2416, 3058, 3367, 3814, 4304, 4091, 5025, 5149, 5333, 5467, 6679, 6890, 7337, 6821, 6904, 6173, 4702, 4639, 4555, 4503, 3110, 2999, 2904, 2969, 2015, 1549, 1743, 747, 562, 50]
theorem starStage5At1031Floor : gate 1031 starStage5At1031Floorf starStage5At1031Floorh starStage5At1031Flooru starStage5At1031Floorv starStage5At1031Floora = true := by decide
def starStage5At1031Projectionf : List Nat := [676, 42, 332, 395, 477, 950, 784, 692, 1, 164, 388, 263]
def starStage5At1031Projectionh : List Nat := [802, 701, 108, 402, 336, 463, 426, 285, 594, 780, 880, 442]
def starStage5At1031Projectionu : List Nat := [75, 56, 491, 47, 86, 84, 997, 63, 1016, 444, 919]
def starStage5At1031Projectionv : List Nat := [442, 321, 702, 283, 440, 700, 867, 782, 691, 18, 1023]
def starStage5At1031Projectiona : List Nat := [393, 590, 1159, 1001, 1150, 1807, 2901, 2814, 3853, 3390, 4712, 4937, 4462, 4924, 4077, 4629, 3862, 2912, 1998, 1658, 1340, 673]
theorem starStage5At1031Projection : gate 1031 starStage5At1031Projectionf starStage5At1031Projectionh starStage5At1031Projectionu starStage5At1031Projectionv starStage5At1031Projectiona = true := by decide
def starStage5At1129Floorf : List Nat := [731, 99, 17, 740, 76, 686, 232, 30, 137, 621, 226, 1061, 544, 232, 102, 569, 164, 1]
def starStage5At1129Floorh : List Nat := [996, 491, 149, 110, 441, 1045, 331, 1049, 222, 549, 670, 545, 419, 480, 1057, 270, 716]
def starStage5At1129Flooru : List Nat := [67, 172, 882, 388, 950, 669, 306, 432, 10, 803, 74, 1054, 716, 983, 32, 875]
def starStage5At1129Floorv : List Nat := [173, 802, 881, 186, 378, 330, 745, 287, 651, 945, 154, 1096, 46, 805, 166, 135, 691]
def starStage5At1129Floora : List Nat := [196, 900, 1736, 1045, 1456, 2192, 2709, 3480, 3168, 4332, 3456, 5211, 4940, 6321, 6194, 6787, 8028, 5618, 7236, 4164, 6258, 4677, 5084, 4601, 4341, 3552, 2929, 2945, 1474, 1209, 1231, 378, 439]
theorem starStage5At1129Floor : gate 1129 starStage5At1129Floorf starStage5At1129Floorh starStage5At1129Flooru starStage5At1129Floorv starStage5At1129Floora = true := by decide
def starStage5At1129Projectionf : List Nat := [1003, 232, 1087, 1091, 664, 518, 289, 990, 384, 210, 573, 1058]
def starStage5At1129Projectionh : List Nat := [853, 554, 951, 554, 56, 106, 467, 441, 423, 574, 435, 994]
def starStage5At1129Projectionu : List Nat := [3, 692, 835, 955, 684, 684, 973, 1095, 336, 73, 744]
def starStage5At1129Projectionv : List Nat := [1009, 722, 794, 802, 450, 816, 267, 299, 505, 200, 537]
def starStage5At1129Projectiona : List Nat := [765, 1656, 2691, 3788, 4085, 4916, 5295, 5689, 6023, 6347, 7089, 6351, 6369, 5768, 4983, 3485, 3170, 3099, 2224, 1285, 829, 1170]
theorem starStage5At1129Projection : gate 1129 starStage5At1129Projectionf starStage5At1129Projectionh starStage5At1129Projectionu starStage5At1129Projectionv starStage5At1129Projectiona = true := by decide
end RKCert.Portable.SDIRK8SevenOrdinaryEarlyCopyAtSilentEighth
end
