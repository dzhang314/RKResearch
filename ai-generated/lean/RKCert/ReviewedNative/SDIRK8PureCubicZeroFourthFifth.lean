module

public import Init
/-! Quartic terminal norm products over the entire coprime pure-cubic zero-fourth and zero-fifth head fibers. -/

@[expose] public section
namespace RKCert.Portable.SDIRK8PureCubicZeroFourthFifth
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
private def radix : Nat := 2^32
private def enc (xs : List Nat) : Nat := xs.foldr (fun x a => x+radix*a) 0
private def get (v : List Nat) (i : Nat) : Nat := v[i]?.getD 0
private def cert (n m a0 b0 : Nat) (d : List (List Nat)) : Bool :=
  match d with
  | [f,q,a,b,h] =>
    f.length == n+1 && get f n == a0 && q.length == m+1 && get q m == b0 &&
    a.length ≤ m && b.length ≤ n && h.length ≤ n+m &&
    [f,q,a,b].all (fun z => z.all (fun i => decide (i<1129))) &&
    h.all (fun i => decide (1129*i+1<radix)) &&
    decide ((n+m+2)*1128^2<radix) &&
    enc f * enc a + enc q * enc b == 1+1129*enc h
  | _ => false
private def starCenterFour : List (List Nat) := [[1123, 18, 1120, 1], [252, 213, 855], [316, 406], [917, 5, 1114], [519, 583, 1264, 617, 844]]
theorem starCenterFourCoprime : cert 3 2 1 855 starCenterFour = true := by decide
private def starOuterFour : List (List Nat) := [[1123, 18, 1120, 1], [628, 457, 355], [298, 368], [526, 903, 864], [589, 1086, 1313, 999, 272]]
theorem starOuterFourCoprime : cert 3 2 1 355 starOuterFour = true := by decide
private def arithmeticCenterFour : List (List Nat) := [[476, 935, 985, 1], [833, 423, 788], [324, 567], [891, 1023, 1081], [794, 1596, 2555, 1614, 755]]
theorem arithmeticCenterFourCoprime : cert 3 2 1 788 arithmeticCenterFour = true := by decide
private def arithmeticOuterFour : List (List Nat) := [[476, 935, 985, 1], [709, 456, 313], [617, 233], [917, 765, 176], [836, 1460, 1405, 487, 49]]
theorem arithmeticOuterFourCoprime : cert 3 2 1 313 arithmeticOuterFour = true := by decide
private def starCenterFive : List (List Nat) := [[1, 1037, 285, 859, 140, 278, 365, 545, 433, 641, 947, 1109, 782, 1], [269, 541, 984, 549, 504, 276, 300, 1073, 127, 553, 279, 1, 612], [421, 501, 878, 779, 1021, 245, 940, 1013, 885, 106, 566, 764], [53, 1068, 847, 120, 952, 30, 1035, 664, 425, 1069, 748, 868, 899], [13, 667, 1327, 2645, 2937, 3438, 3247, 4119, 5397, 5942, 5801, 7639, 6923, 8544, 7553, 5717, 6047, 4678, 5373, 4218, 2569, 2506, 1771, 1001, 488]]
theorem starCenterFiveCoprime : cert 13 12 1 612 starCenterFive = true := by decide
private def starOuterFive : List (List Nat) := [[342, 612, 570, 212, 756, 608, 316, 668, 1094, 498, 1037, 542, 937, 1], [418, 970, 718, 1043, 375, 287, 2, 716, 361, 153, 246, 616, 452], [561, 280, 633, 889, 1069, 982, 899, 110, 1093, 578, 892, 451], [381, 318, 1004, 1067, 259, 912, 489, 365, 90, 410, 1063, 817, 566], [311, 834, 1514, 2671, 3625, 4303, 4773, 4790, 5293, 5441, 7023, 6975, 8477, 8402, 7727, 6320, 5571, 4719, 4519, 3027, 2986, 2322, 1952, 1011, 227]]
theorem starOuterFiveCoprime : cert 13 12 1 452 starOuterFive = true := by decide
private def arithmeticCenterFive : List (List Nat) := [[824, 796, 1103, 381, 338, 440, 818, 400, 817, 29, 855, 357, 301, 679, 503, 940, 344, 297, 662, 791, 645, 1], [120, 234, 485, 700, 217, 2, 109, 781, 581, 803, 1059, 682, 968, 29, 57, 67, 978, 156, 479, 751, 781], [561, 309, 632, 443, 312, 583, 18, 210, 1057, 189, 1112, 832, 366, 588, 204, 954, 195, 175, 123, 1126], [1106, 129, 658, 596, 814, 657, 71, 317, 280, 262, 266, 91, 1107, 621, 550, 769, 945, 9, 478, 932, 983], [527, 864, 1799, 2201, 2215, 2532, 2691, 3371, 3786, 3933, 5927, 5886, 7000, 6530, 6725, 7835, 8393, 6993, 7919, 8802, 9393, 9809, 8887, 9689, 7786, 7892, 6909, 6955, 7072, 6355, 6290, 5303, 5158, 3108, 3734, 3256, 2446, 1702, 2227, 1942, 681]]
theorem arithmeticCenterFiveCoprime : cert 21 20 1 781 arithmeticCenterFive = true := by decide
private def arithmeticOuterFive : List (List Nat) := [[687, 1045, 854, 83, 129, 414, 125, 841, 283, 1018, 651, 289, 452, 136, 307, 376, 668, 10, 604, 36, 957, 1], [476, 279, 181, 892, 764, 1099, 1088, 243, 903, 776, 228, 611, 886, 399, 416, 369, 288, 336, 132, 905, 192], [41, 690, 596, 479, 1025, 1060, 119, 299, 227, 234, 54, 547, 497, 570, 503, 550, 779, 5, 876, 746], [752, 340, 605, 998, 146, 12, 468, 806, 542, 367, 812, 433, 323, 292, 511, 304, 788, 543, 173, 767, 149], [342, 787, 1492, 2587, 2756, 3735, 4667, 3876, 4306, 4610, 4821, 6205, 6998, 7095, 7730, 7592, 7697, 7276, 7473, 9137, 9036, 8461, 8362, 7482, 6487, 7273, 5238, 5390, 5089, 4171, 3472, 3577, 2774, 2558, 2562, 1986, 1992, 797, 1428, 883, 26]]
theorem arithmeticOuterFiveCoprime : cert 21 20 1 192 arithmeticOuterFive = true := by decide
end RKCert.Portable.SDIRK8PureCubicZeroFourthFifth
