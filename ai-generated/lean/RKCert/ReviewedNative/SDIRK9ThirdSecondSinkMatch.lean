module

public import Init

set_option maxRecDepth 32768

/-! Every nonconstant residue-field veto has a finite polynomial Bézout receipt.
    The physical projection and field transfer are source proofs. -/
@[expose] public section
namespace RKCert.Portable.SDIRK9ThirdSecondSinkMatch
def value (f : List Nat) (x p : Nat) : Nat := f.foldr (fun a v => (a+x*v)%p) 0
def window (p lo n : Nat) (f g a b : List Nat) : Bool :=
  (List.range n).all fun i =>
    let x := lo+i
    (value f x p*value a x p+value g x p*value b x p)%p == 1
def f0 : List Nat := [5, 1]
def g0 : List Nat := [1]
def a0 : List Nat := []
def b0 : List Nat := [1]
theorem unit0_0 : window 233 0 1 f0 g0 a0 b0 = true := by decide
def f1 : List Nat := [20, 1]
def g1 : List Nat := [1]
def a1 : List Nat := []
def b1 : List Nat := [1]
theorem unit1_0 : window 233 0 1 f1 g1 a1 b1 = true := by decide
def f2 : List Nat := [44, 1]
def g2 : List Nat := [1]
def a2 : List Nat := []
def b2 : List Nat := [1]
theorem unit2_0 : window 233 0 1 f2 g2 a2 b2 = true := by decide
def f3 : List Nat := [115, 1]
def g3 : List Nat := [1]
def a3 : List Nat := []
def b3 : List Nat := [1]
theorem unit3_0 : window 233 0 1 f3 g3 a3 b3 = true := by decide
def f4 : List Nat := [163, 1]
def g4 : List Nat := [1]
def a4 : List Nat := []
def b4 : List Nat := [1]
theorem unit4_0 : window 233 0 1 f4 g4 a4 b4 = true := by decide
def f5 : List Nat := [190, 1]
def g5 : List Nat := [1]
def a5 : List Nat := []
def b5 : List Nat := [1]
theorem unit5_0 : window 233 0 1 f5 g5 a5 b5 = true := by decide
def f6 : List Nat := [93, 123, 1]
def g6 : List Nat := [170, 1]
def a6 : List Nat := [55]
def b6 : List Nat := [22, 178]
theorem unit6_0 : window 233 0 3 f6 g6 a6 b6 = true := by decide
def f7 : List Nat := [106, 183, 1]
def g7 : List Nat := [145, 1]
def a7 : List Nat := [88]
def b7 : List Nat := [151, 145]
theorem unit7_0 : window 233 0 3 f7 g7 a7 b7 = true := by decide
def f8 : List Nat := [176, 72, 1]
def g8 : List Nat := [100, 1]
def a8 : List Nat := [211]
def b8 : List Nat := [83, 22]
theorem unit8_0 : window 233 0 3 f8 g8 a8 b8 = true := by decide
def f9 : List Nat := [160, 118, 145, 122, 227, 1]
def g9 : List Nat := [10, 72, 149, 227, 1]
def a9 : List Nat := [133, 216, 101, 17]
def b9 : List Nat := [39, 146, 10, 132, 216]
theorem unit9_0 : window 233 0 8 f9 g9 a9 b9 = true := by decide
theorem unit9_8 : window 233 8 1 f9 g9 a9 b9 = true := by decide
def f10 : List Nat := [46, 192, 147, 191, 169, 36, 1]
def g10 : List Nat := [124, 86, 8, 47, 153, 1]
def a10 : List Nat := [146, 46, 47, 85, 208]
def b10 : List Nat := [192, 225, 2, 65, 19, 25]
theorem unit10_0 : window 233 0 8 f10 g10 a10 b10 = true := by decide
theorem unit10_8 : window 233 8 3 f10 g10 a10 b10 = true := by decide
def f11 : List Nat := [86, 116, 144, 26, 7, 216, 1]
def g11 : List Nat := [7, 168, 111, 6, 155, 1]
def a11 : List Nat := [63, 62, 41, 20, 4]
def b11 : List Nat := [25, 124, 158, 207, 202, 229]
theorem unit11_0 : window 233 0 8 f11 g11 a11 b11 = true := by decide
theorem unit11_8 : window 233 8 3 f11 g11 a11 b11 = true := by decide
def f12 : List Nat := [141, 67, 204, 152, 23, 132, 108, 202, 95, 132, 189, 214, 226, 1]
def g12 : List Nat := [7, 37, 4, 1, 213, 224, 87, 200, 12, 111, 179, 46, 1]
def a12 : List Nat := [66, 204, 139, 176, 3, 118, 14, 210, 187, 14, 4, 184]
def b12 : List Nat := [102, 79, 38, 1, 96, 124, 105, 67, 102, 22, 215, 195, 49]
theorem unit12_0 : window 233 0 8 f12 g12 a12 b12 = true := by decide
theorem unit12_8 : window 233 8 8 f12 g12 a12 b12 = true := by decide
theorem unit12_16 : window 233 16 8 f12 g12 a12 b12 = true := by decide
theorem unit12_24 : window 233 24 1 f12 g12 a12 b12 = true := by decide
def f13 : List Nat := [183, 10, 160, 130, 96, 192, 146, 191, 9, 123, 44, 81, 29, 190, 88, 177, 203, 90, 166, 49, 9, 148, 51, 1]
def g13 : List Nat := [63, 220, 144, 57, 51, 97, 173, 69, 223, 146, 219, 64, 143, 200, 113, 156, 80, 90, 152, 49, 146, 1]
def a13 : List Nat := [122, 105, 121, 77, 158, 83, 74, 213, 198, 140, 71, 0, 125, 91, 5, 152, 89, 95, 165, 229, 79]
def b13 : List Nat := [193, 89, 153, 146, 134, 225, 219, 154, 220, 79, 152, 107, 70, 109, 196, 18, 86, 183, 113, 78, 91, 53, 154]
theorem unit13_0 : window 233 0 8 f13 g13 a13 b13 = true := by decide
theorem unit13_8 : window 233 8 8 f13 g13 a13 b13 = true := by decide
theorem unit13_16 : window 233 16 8 f13 g13 a13 b13 = true := by decide
theorem unit13_24 : window 233 24 8 f13 g13 a13 b13 = true := by decide
theorem unit13_32 : window 233 32 8 f13 g13 a13 b13 = true := by decide
theorem unit13_40 : window 233 40 4 f13 g13 a13 b13 = true := by decide
def f14 : List Nat := [186, 98, 16, 75, 174, 132, 16, 118, 209, 182, 114, 157, 106, 34, 228, 192, 30, 164, 159, 63, 189, 138, 75, 84, 125, 214, 70, 1]
def g14 : List Nat := [159, 46, 161, 38, 184, 192, 41, 201, 41, 229, 96, 201, 73, 8, 108, 205, 130, 149, 7, 38, 44, 75, 119, 155, 187, 128, 1]
def a14 : List Nat := [99, 159, 125, 63, 212, 98, 147, 98, 96, 25, 166, 216, 59, 0, 112, 20, 56, 66, 219, 82, 121, 68, 131, 144, 208, 119]
def b14 : List Nat := [189, 50, 47, 23, 94, 13, 203, 186, 146, 175, 224, 225, 224, 16, 157, 154, 150, 115, 187, 153, 112, 93, 9, 193, 166, 170, 114]
theorem unit14_0 : window 233 0 8 f14 g14 a14 b14 = true := by decide
theorem unit14_8 : window 233 8 8 f14 g14 a14 b14 = true := by decide
theorem unit14_16 : window 233 16 8 f14 g14 a14 b14 = true := by decide
theorem unit14_24 : window 233 24 8 f14 g14 a14 b14 = true := by decide
theorem unit14_32 : window 233 32 8 f14 g14 a14 b14 = true := by decide
theorem unit14_40 : window 233 40 8 f14 g14 a14 b14 = true := by decide
theorem unit14_48 : window 233 48 5 f14 g14 a14 b14 = true := by decide
def f15 : List Nat := [71, 203, 216, 221, 223, 109, 69, 34, 209, 212, 193, 8, 209, 39, 93, 80, 148, 225, 81, 36, 32, 14, 26, 6, 151, 138, 20, 62, 229, 49, 161, 46, 192, 121, 157, 151, 67, 19, 100, 163, 221, 177, 85, 1]
def g15 : List Nat := [86, 144, 208, 94, 128, 8, 166, 102, 197, 67, 94, 209, 139, 105, 219, 219, 125, 131, 60, 85, 75, 97, 37, 48, 45, 128, 35, 169, 28, 4, 53, 135, 105, 42, 184, 176, 130, 174, 31, 138, 162, 193, 1]
def a15 : List Nat := [113, 62, 153, 20, 222, 97, 27, 27, 106, 81, 25, 144, 116, 107, 216, 45, 36, 200, 38, 65, 179, 53, 59, 222, 228, 77, 118, 50, 231, 197, 123, 12, 69, 81, 219, 217, 60, 4, 210, 21, 130, 155]
def b15 : List Nat := [221, 30, 59, 183, 173, 168, 110, 40, 202, 224, 56, 50, 180, 7, 228, 78, 144, 126, 135, 176, 37, 30, 86, 101, 216, 125, 115, 81, 162, 87, 112, 109, 152, 32, 33, 8, 165, 91, 77, 53, 2, 67, 78]
theorem unit15_0 : window 233 0 8 f15 g15 a15 b15 = true := by decide
theorem unit15_8 : window 233 8 8 f15 g15 a15 b15 = true := by decide
theorem unit15_16 : window 233 16 8 f15 g15 a15 b15 = true := by decide
theorem unit15_24 : window 233 24 8 f15 g15 a15 b15 = true := by decide
theorem unit15_32 : window 233 32 8 f15 g15 a15 b15 = true := by decide
theorem unit15_40 : window 233 40 8 f15 g15 a15 b15 = true := by decide
theorem unit15_48 : window 233 48 8 f15 g15 a15 b15 = true := by decide
theorem unit15_56 : window 233 56 8 f15 g15 a15 b15 = true := by decide
theorem unit15_64 : window 233 64 8 f15 g15 a15 b15 = true := by decide
theorem unit15_72 : window 233 72 8 f15 g15 a15 b15 = true := by decide
theorem unit15_80 : window 233 80 5 f15 g15 a15 b15 = true := by decide
def f16 : List Nat := [26, 1]
def g16 : List Nat := [1]
def a16 : List Nat := []
def b16 : List Nat := [1]
theorem unit16_0 : window 1009 0 1 f16 g16 a16 b16 = true := by decide
def f17 : List Nat := [312, 1]
def g17 : List Nat := [1]
def a17 : List Nat := []
def b17 : List Nat := [1]
theorem unit17_0 : window 1009 0 1 f17 g17 a17 b17 = true := by decide
def f18 : List Nat := [508, 1]
def g18 : List Nat := [1]
def a18 : List Nat := []
def b18 : List Nat := [1]
theorem unit18_0 : window 1009 0 1 f18 g18 a18 b18 = true := by decide
def f19 : List Nat := [519, 1]
def g19 : List Nat := [1]
def a19 : List Nat := []
def b19 : List Nat := [1]
theorem unit19_0 : window 1009 0 1 f19 g19 a19 b19 = true := by decide
def f20 : List Nat := [650, 1]
def g20 : List Nat := [1]
def a20 : List Nat := []
def b20 : List Nat := [1]
theorem unit20_0 : window 1009 0 1 f20 g20 a20 b20 = true := by decide
def f21 : List Nat := [155, 693, 1]
def g21 : List Nat := [808, 1]
def a21 : List Nat := [192]
def b21 : List Nat := [891, 817]
theorem unit21_0 : window 1009 0 3 f21 g21 a21 b21 = true := by decide
def f22 : List Nat := [433, 864, 1]
def g22 : List Nat := [890, 1]
def a22 : List Nat := [907]
def b22 : List Nat := [375, 102]
theorem unit22_0 : window 1009 0 3 f22 g22 a22 b22 = true := by decide
def f23 : List Nat := [4, 3, 1003, 1]
def g23 : List Nat := [519, 298, 1]
def a23 : List Nat := [316, 546]
def b23 : List Nat := [400, 192, 463]
theorem unit23_0 : window 1009 0 5 f23 g23 a23 b23 = true := by decide
def f24 : List Nat := [417, 399, 844, 1]
def g24 : List Nat := [328, 156, 1]
def a24 : List Nat := [575, 900]
def b24 : List Nat := [198, 760, 109]
theorem unit24_0 : window 1009 0 5 f24 g24 a24 b24 = true := by decide
def f25 : List Nat := [428, 547, 119, 1]
def g25 : List Nat := [645, 414, 1]
def a25 : List Nat := [135, 759]
def b25 : List Nat := [350, 781, 250]
theorem unit25_0 : window 1009 0 5 f25 g25 a25 b25 = true := by decide
def f26 : List Nat := [965, 249, 217, 1]
def g26 : List Nat := [983, 260, 1]
def a26 : List Nat := [630, 989]
def b26 : List Nat := [913, 528, 20]
theorem unit26_0 : window 1009 0 5 f26 g26 a26 b26 = true := by decide
def f27 : List Nat := [844, 123, 411, 754, 865, 660, 296, 1]
def g27 : List Nat := [905, 665, 747, 175, 409, 254, 1]
def a27 : List Nat := [850, 512, 346, 940, 937, 796]
def b27 : List Nat := [0, 290, 943, 130, 36, 946, 213]
theorem unit27_0 : window 1009 0 8 f27 g27 a27 b27 = true := by decide
theorem unit27_8 : window 1009 8 5 f27 g27 a27 b27 = true := by decide
def f28 : List Nat := [711, 660, 721, 275, 305, 731, 946, 920, 948, 114, 1]
def g28 : List Nat := [632, 520, 641, 585, 409, 100, 882, 743, 142, 1]
def a28 : List Nat := [112, 590, 835, 780, 53, 547, 118, 897, 943]
def b28 : List Nat := [792, 972, 515, 894, 555, 114, 314, 262, 282, 66]
theorem unit28_0 : window 1009 0 8 f28 g28 a28 b28 = true := by decide
theorem unit28_8 : window 1009 8 8 f28 g28 a28 b28 = true := by decide
theorem unit28_16 : window 1009 16 3 f28 g28 a28 b28 = true := by decide
def f29 : List Nat := [913, 23, 57, 862, 649, 762, 573, 763, 432, 424, 972, 1]
def g29 : List Nat := [149, 833, 459, 79, 646, 591, 645, 1003, 922, 455, 1]
def a29 : List Nat := [743, 357, 5, 85, 694, 806, 75, 109, 111, 242]
def b29 : List Nat := [411, 120, 395, 157, 610, 647, 693, 859, 561, 900, 767]
theorem unit29_0 : window 1009 0 8 f29 g29 a29 b29 = true := by decide
theorem unit29_8 : window 1009 8 8 f29 g29 a29 b29 = true := by decide
theorem unit29_16 : window 1009 16 5 f29 g29 a29 b29 = true := by decide
def f30 : List Nat := [337, 775, 644, 808, 196, 37, 464, 448, 205, 76, 63, 118, 498, 439, 1]
def g30 : List Nat := [981, 528, 306, 201, 51, 849, 908, 810, 718, 880, 953, 986, 130, 1]
def a30 : List Nat := [945, 975, 176, 16, 896, 788, 960, 831, 864, 938, 717, 24, 984]
def b30 : List Nat := [563, 436, 242, 706, 770, 202, 205, 412, 377, 534, 852, 561, 638, 25]
theorem unit30_0 : window 1009 0 8 f30 g30 a30 b30 = true := by decide
theorem unit30_8 : window 1009 8 8 f30 g30 a30 b30 = true := by decide
theorem unit30_16 : window 1009 16 8 f30 g30 a30 b30 = true := by decide
theorem unit30_24 : window 1009 24 3 f30 g30 a30 b30 = true := by decide
def f31 : List Nat := [334, 480, 489, 369, 13, 816, 588, 671, 753, 27, 59, 241, 399, 416, 750, 933, 771, 777, 297, 7, 807, 478, 217, 51, 400, 864, 494, 87, 1]
def g31 : List Nat := [786, 57, 584, 346, 495, 202, 141, 616, 175, 839, 371, 294, 340, 166, 562, 94, 681, 777, 430, 259, 111, 22, 231, 438, 687, 797, 98, 1]
def a31 : List Nat := [745, 194, 764, 41, 75, 529, 653, 359, 914, 501, 56, 257, 68, 457, 721, 688, 873, 915, 966, 83, 484, 669, 732, 426, 851, 357, 882]
def b31 : List Nat := [781, 483, 817, 810, 559, 796, 312, 744, 946, 372, 364, 105, 791, 814, 124, 907, 584, 258, 363, 51, 147, 542, 705, 442, 798, 601, 264, 127]
theorem unit31_0 : window 1009 0 8 f31 g31 a31 b31 = true := by decide
theorem unit31_8 : window 1009 8 8 f31 g31 a31 b31 = true := by decide
theorem unit31_16 : window 1009 16 8 f31 g31 a31 b31 = true := by decide
theorem unit31_24 : window 1009 24 8 f31 g31 a31 b31 = true := by decide
theorem unit31_32 : window 1009 32 8 f31 g31 a31 b31 = true := by decide
theorem unit31_40 : window 1009 40 8 f31 g31 a31 b31 = true := by decide
theorem unit31_48 : window 1009 48 7 f31 g31 a31 b31 = true := by decide
def f32 : List Nat := [245, 131, 996, 608, 809, 411, 314, 234, 283, 321, 173, 637, 771, 695, 565, 853, 542, 1007, 698, 551, 909, 92, 785, 1005, 861, 883, 455, 280, 378, 571, 111, 3, 383, 151, 787, 113, 587, 131, 29, 69, 155, 830, 970, 505, 1]
def g32 : List Nat := [211, 646, 58, 1007, 95, 661, 989, 650, 194, 511, 183, 323, 462, 789, 207, 830, 777, 813, 524, 994, 664, 246, 223, 371, 225, 356, 708, 195, 135, 650, 588, 333, 457, 370, 910, 263, 607, 140, 736, 932, 164, 473, 466, 1]
def a32 : List Nat := [996, 360, 192, 337, 903, 945, 320, 605, 79, 84, 892, 795, 393, 470, 546, 276, 802, 185, 100, 620, 868, 134, 837, 931, 290, 836, 845, 151, 27, 852, 558, 384, 828, 889, 537, 159, 457, 850, 748, 164, 40, 794, 970]
def b32 : List Nat := [785, 558, 866, 850, 852, 20, 660, 479, 814, 843, 919, 277, 353, 687, 174, 578, 544, 339, 853, 999, 134, 16, 515, 631, 933, 812, 387, 486, 173, 902, 557, 129, 699, 85, 432, 527, 479, 754, 829, 312, 600, 17, 727, 39]
theorem unit32_0 : window 1009 0 8 f32 g32 a32 b32 = true := by decide
theorem unit32_8 : window 1009 8 8 f32 g32 a32 b32 = true := by decide
theorem unit32_16 : window 1009 16 8 f32 g32 a32 b32 = true := by decide
theorem unit32_24 : window 1009 24 8 f32 g32 a32 b32 = true := by decide
theorem unit32_32 : window 1009 32 8 f32 g32 a32 b32 = true := by decide
theorem unit32_40 : window 1009 40 8 f32 g32 a32 b32 = true := by decide
theorem unit32_48 : window 1009 48 8 f32 g32 a32 b32 = true := by decide
theorem unit32_56 : window 1009 56 8 f32 g32 a32 b32 = true := by decide
theorem unit32_64 : window 1009 64 8 f32 g32 a32 b32 = true := by decide
theorem unit32_72 : window 1009 72 8 f32 g32 a32 b32 = true := by decide
theorem unit32_80 : window 1009 80 7 f32 g32 a32 b32 = true := by decide
end RKCert.Portable.SDIRK9ThirdSecondSinkMatch
end
