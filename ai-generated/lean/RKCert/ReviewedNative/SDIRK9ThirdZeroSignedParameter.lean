module

public import Init

set_option maxRecDepth 32768

/-! Every nonconstant residue-field veto has a finite polynomial Bézout receipt.
    The physical projection and field transfer are source proofs. -/
@[expose] public section
namespace RKCert.Portable.SDIRK9ThirdZeroSignedParameter
def value (f : List Nat) (x p : Nat) : Nat := f.foldr (fun a v => (a+x*v)%p) 0
def window (p lo n : Nat) (f g a b : List Nat) : Bool :=
  (List.range n).all fun i =>
    let x := lo+i
    (value f x p*value a x p+value g x p*value b x p)%p == 1
def f0 : List Nat := [20, 1]
def g0 : List Nat := [1]
def a0 : List Nat := []
def b0 : List Nat := [1]
theorem unit0_0 : window 233 0 1 f0 g0 a0 b0 = true := by decide
def f1 : List Nat := [44, 1]
def g1 : List Nat := [1]
def a1 : List Nat := []
def b1 : List Nat := [1]
theorem unit1_0 : window 233 0 1 f1 g1 a1 b1 = true := by decide
def f2 : List Nat := [152, 1]
def g2 : List Nat := [1]
def a2 : List Nat := []
def b2 : List Nat := [1]
theorem unit2_0 : window 233 0 1 f2 g2 a2 b2 = true := by decide
def f3 : List Nat := [156, 1]
def g3 : List Nat := [1]
def a3 : List Nat := []
def b3 : List Nat := [1]
theorem unit3_0 : window 233 0 1 f3 g3 a3 b3 = true := by decide
def f4 : List Nat := [190, 1]
def g4 : List Nat := [1]
def a4 : List Nat := []
def b4 : List Nat := [1]
theorem unit4_0 : window 233 0 1 f4 g4 a4 b4 = true := by decide
def f5 : List Nat := [225, 1]
def g5 : List Nat := [1]
def a5 : List Nat := []
def b5 : List Nat := [1]
theorem unit5_0 : window 233 0 1 f5 g5 a5 b5 = true := by decide
def f6 : List Nat := [106, 183, 1]
def g6 : List Nat := [206, 1]
def a6 : List Nat := [19]
def b6 : List Nat := [204, 214]
theorem unit6_0 : window 233 0 3 f6 g6 a6 b6 = true := by decide
def f7 : List Nat := [149, 154, 1]
def g7 : List Nat := [219, 1]
def a7 : List Nat := [124]
def b7 : List Nat := [138, 109]
theorem unit7_0 : window 233 0 3 f7 g7 a7 b7 = true := by decide
def f8 : List Nat := [8, 183, 153, 42, 1]
def g8 : List Nat := [45, 221, 97, 1]
def a8 : List Nat := [8, 92, 7]
def b8 : List Nat := [185, 104, 60, 226]
theorem unit8_0 : window 233 0 7 f8 g8 a8 b8 = true := by decide
def f9 : List Nat := [64, 1, 76, 150, 224, 127, 97, 220, 119, 174, 1]
def g9 : List Nat := [13, 31, 210, 223, 129, 103, 135, 55, 201, 1]
def a9 : List Nat := [214, 29, 161, 119, 86, 89, 157, 23, 223]
def b9 : List Nat := [4, 118, 189, 55, 110, 18, 105, 153, 173, 10]
theorem unit9_0 : window 233 0 8 f9 g9 a9 b9 = true := by decide
theorem unit9_8 : window 233 8 8 f9 g9 a9 b9 = true := by decide
theorem unit9_16 : window 233 16 3 f9 g9 a9 b9 = true := by decide
def f10 : List Nat := [119, 197, 71, 31, 108, 140, 133, 89, 170, 5, 183, 227, 73, 1]
def g10 : List Nat := [168, 102, 102, 140, 120, 130, 204, 193, 56, 126, 105, 39, 1]
def a10 : List Nat := [38, 180, 201, 72, 151, 5, 223, 227, 114, 15, 75, 190]
def b10 : List Nat := [152, 38, 38, 94, 128, 149, 37, 13, 19, 59, 185, 222, 43]
theorem unit10_0 : window 233 0 8 f10 g10 a10 b10 = true := by decide
theorem unit10_8 : window 233 8 8 f10 g10 a10 b10 = true := by decide
theorem unit10_16 : window 233 16 8 f10 g10 a10 b10 = true := by decide
theorem unit10_24 : window 233 24 1 f10 g10 a10 b10 = true := by decide
def f11 : List Nat := [47, 167, 155, 171, 52, 89, 154, 141, 147, 37, 203, 116, 101, 13, 115, 27, 144, 92, 185, 15, 172, 212, 99, 211, 1]
def g11 : List Nat := [96, 141, 112, 166, 214, 31, 17, 132, 153, 212, 155, 191, 171, 100, 13, 202, 111, 180, 152, 89, 212, 197, 81, 1]
def a11 : List Nat := [25, 94, 123, 225, 3, 113, 123, 22, 114, 79, 93, 124, 178, 110, 145, 157, 154, 36, 68, 14, 33, 210, 39]
def b11 : List Nat := [80, 9, 190, 156, 226, 96, 65, 62, 211, 92, 99, 143, 213, 228, 206, 159, 100, 141, 34, 29, 65, 146, 79, 194]
theorem unit11_0 : window 233 0 8 f11 g11 a11 b11 = true := by decide
theorem unit11_8 : window 233 8 8 f11 g11 a11 b11 = true := by decide
theorem unit11_16 : window 233 16 8 f11 g11 a11 b11 = true := by decide
theorem unit11_24 : window 233 24 8 f11 g11 a11 b11 = true := by decide
theorem unit11_32 : window 233 32 8 f11 g11 a11 b11 = true := by decide
theorem unit11_40 : window 233 40 7 f11 g11 a11 b11 = true := by decide
def f12 : List Nat := [151, 208, 170, 207, 42, 70, 115, 5, 5, 136, 218, 26, 194, 72, 205, 122, 205, 146, 155, 93, 44, 114, 80, 143, 1]
def g12 : List Nat := [192, 193, 25, 47, 151, 14, 168, 214, 168, 82, 199, 49, 157, 132, 191, 197, 206, 178, 135, 173, 45, 79, 74, 1]
def a12 : List Nat := [14, 168, 126, 83, 203, 141, 22, 204, 109, 165, 160, 218, 184, 40, 168, 102, 45, 34, 29, 5, 29, 119, 183]
def b12 : List Nat := [97, 203, 133, 50, 164, 216, 108, 180, 20, 38, 126, 93, 90, 171, 185, 207, 183, 205, 215, 161, 59, 33, 69, 50]
theorem unit12_0 : window 233 0 8 f12 g12 a12 b12 = true := by decide
theorem unit12_8 : window 233 8 8 f12 g12 a12 b12 = true := by decide
theorem unit12_16 : window 233 16 8 f12 g12 a12 b12 = true := by decide
theorem unit12_24 : window 233 24 8 f12 g12 a12 b12 = true := by decide
theorem unit12_32 : window 233 32 8 f12 g12 a12 b12 = true := by decide
theorem unit12_40 : window 233 40 7 f12 g12 a12 b12 = true := by decide
def f13 : List Nat := [61, 43, 142, 16, 25, 216, 76, 64, 54, 149, 156, 54, 92, 200, 87, 73, 71, 140, 40, 103, 93, 156, 193, 158, 101, 145, 179, 78, 153, 87, 212, 81, 113, 35, 124, 54, 169, 4, 1, 19, 84, 184, 120, 29, 67, 202, 51, 87, 185, 215, 1]
def g13 : List Nat := [80, 5, 7, 229, 35, 118, 89, 32, 194, 80, 121, 91, 232, 159, 144, 168, 216, 194, 90, 27, 142, 108, 67, 58, 79, 138, 76, 211, 4, 158, 36, 105, 39, 51, 40, 63, 214, 137, 155, 170, 186, 99, 218, 0, 131, 136, 68, 232, 95, 1]
def a13 : List Nat := [82, 35, 111, 128, 200, 157, 103, 8, 202, 183, 198, 181, 172, 207, 146, 129, 205, 113, 138, 156, 98, 29, 164, 216, 99, 105, 44, 207, 53, 7, 79, 37, 171, 16, 52, 25, 21, 5, 127, 201, 177, 64, 110, 85, 29, 13, 187, 204, 51]
def b13 : List Nat := [220, 198, 98, 110, 88, 58, 158, 228, 110, 117, 184, 70, 119, 69, 181, 201, 26, 193, 184, 202, 113, 131, 5, 152, 88, 206, 95, 196, 128, 49, 10, 122, 10, 21, 165, 43, 212, 35, 48, 9, 123, 63, 198, 144, 63, 183, 153, 163, 200, 182]
theorem unit13_0 : window 233 0 8 f13 g13 a13 b13 = true := by decide
theorem unit13_8 : window 233 8 8 f13 g13 a13 b13 = true := by decide
theorem unit13_16 : window 233 16 8 f13 g13 a13 b13 = true := by decide
theorem unit13_24 : window 233 24 8 f13 g13 a13 b13 = true := by decide
theorem unit13_32 : window 233 32 8 f13 g13 a13 b13 = true := by decide
theorem unit13_40 : window 233 40 8 f13 g13 a13 b13 = true := by decide
theorem unit13_48 : window 233 48 8 f13 g13 a13 b13 = true := by decide
theorem unit13_56 : window 233 56 8 f13 g13 a13 b13 = true := by decide
theorem unit13_64 : window 233 64 8 f13 g13 a13 b13 = true := by decide
theorem unit13_72 : window 233 72 8 f13 g13 a13 b13 = true := by decide
theorem unit13_80 : window 233 80 8 f13 g13 a13 b13 = true := by decide
theorem unit13_88 : window 233 88 8 f13 g13 a13 b13 = true := by decide
theorem unit13_96 : window 233 96 3 f13 g13 a13 b13 = true := by decide
def f14 : List Nat := [263, 1]
def g14 : List Nat := [1]
def a14 : List Nat := []
def b14 : List Nat := [1]
theorem unit14_0 : window 1009 0 1 f14 g14 a14 b14 = true := by decide
def f15 : List Nat := [336, 1]
def g15 : List Nat := [1]
def a15 : List Nat := []
def b15 : List Nat := [1]
theorem unit15_0 : window 1009 0 1 f15 g15 a15 b15 = true := by decide
def f16 : List Nat := [467, 1]
def g16 : List Nat := [1]
def a16 : List Nat := []
def b16 : List Nat := [1]
theorem unit16_0 : window 1009 0 1 f16 g16 a16 b16 = true := by decide
def f17 : List Nat := [519, 1]
def g17 : List Nat := [1]
def a17 : List Nat := []
def b17 : List Nat := [1]
theorem unit17_0 : window 1009 0 1 f17 g17 a17 b17 = true := by decide
def f18 : List Nat := [650, 1]
def g18 : List Nat := [1]
def a18 : List Nat := []
def b18 : List Nat := [1]
theorem unit18_0 : window 1009 0 1 f18 g18 a18 b18 = true := by decide
def f19 : List Nat := [243, 451, 1]
def g19 : List Nat := [902, 1]
def a19 : List Nat := [939]
def b19 : List Nat := [718, 70]
theorem unit19_0 : window 1009 0 3 f19 g19 a19 b19 = true := by decide
def f20 : List Nat := [4, 3, 1003, 1]
def g20 : List Nat := [35, 402, 1]
def a20 : List Nat := [752, 711]
def b20 : List Nat := [433, 762, 298]
theorem unit20_0 : window 1009 0 5 f20 g20 a20 b20 = true := by decide
def f21 : List Nat := [143, 1004, 858, 1]
def g21 : List Nat := [797, 329, 1]
def a21 : List Nat := [434, 862]
def b21 : List Nat := [802, 645, 147]
theorem unit21_0 : window 1009 0 5 f21 g21 a21 b21 = true := by decide
def f22 : List Nat := [536, 720, 725, 1]
def g22 : List Nat := [698, 76, 1]
def a22 : List Nat := [511, 46]
def b22 : List Nat := [991, 914, 963]
theorem unit22_0 : window 1009 0 5 f22 g22 a22 b22 = true := by decide
def f23 : List Nat := [283, 303, 487, 932, 1]
def g23 : List Nat := [440, 71, 271, 1]
def a23 : List Nat := [942, 513, 182]
def b23 : List Nat := [277, 4, 265, 827]
theorem unit23_0 : window 1009 0 7 f23 g23 a23 b23 = true := by decide
def f24 : List Nat := [676, 102, 476, 965, 96, 876, 862, 1]
def g24 : List Nat := [764, 960, 389, 347, 283, 257, 1]
def a24 : List Nat := [398, 168, 458, 80, 256, 704]
def b24 : List Nat := [571, 618, 353, 796, 755, 631, 305]
theorem unit24_0 : window 1009 0 8 f24 g24 a24 b24 = true := by decide
theorem unit24_8 : window 1009 8 5 f24 g24 a24 b24 = true := by decide
def f25 : List Nat := [857, 389, 179, 1004, 776, 633, 553, 1]
def g25 : List Nat := [361, 480, 844, 185, 331, 499, 1]
def a25 : List Nat := [756, 587, 209, 344, 966, 945]
def b25 : List Nat := [609, 624, 810, 637, 963, 472, 64]
theorem unit25_0 : window 1009 0 8 f25 g25 a25 b25 = true := by decide
theorem unit25_8 : window 1009 8 5 f25 g25 a25 b25 = true := by decide
def f26 : List Nat := [781, 835, 687, 333, 477, 728, 853, 322, 1]
def g26 : List Nat := [125, 508, 700, 514, 871, 110, 105, 1]
def a26 : List Nat := [287, 548, 836, 493, 60, 324, 267]
def b26 : List Nat := [580, 955, 733, 950, 249, 988, 259, 742]
theorem unit26_0 : window 1009 0 8 f26 g26 a26 b26 = true := by decide
theorem unit26_8 : window 1009 8 7 f26 g26 a26 b26 = true := by decide
def f27 : List Nat := [823, 620, 199, 757, 953, 586, 721, 184, 580, 397, 196, 246, 939, 1]
def g27 : List Nat := [21, 476, 338, 345, 14, 268, 800, 16, 138, 392, 310, 410, 1]
def a27 : List Nat := [319, 738, 805, 864, 148, 579, 724, 607, 631, 424, 428, 123]
def b27 : List Nat := [327, 325, 247, 122, 417, 227, 139, 16, 181, 263, 508, 90, 886]
theorem unit27_0 : window 1009 0 8 f27 g27 a27 b27 = true := by decide
theorem unit27_8 : window 1009 8 8 f27 g27 a27 b27 = true := by decide
theorem unit27_16 : window 1009 16 8 f27 g27 a27 b27 = true := by decide
theorem unit27_24 : window 1009 24 1 f27 g27 a27 b27 = true := by decide
def f28 : List Nat := [77, 291, 337, 940, 817, 894, 764, 18, 334, 343, 235, 744, 717, 465, 334, 180, 449, 860, 969, 1]
def g28 : List Nat := [524, 130, 407, 578, 214, 486, 545, 977, 423, 192, 672, 667, 414, 353, 771, 826, 35, 969, 1]
def a28 : List Nat := [961, 648, 468, 789, 191, 91, 446, 95, 953, 511, 767, 273, 588, 582, 858, 715, 373, 586]
def b28 : List Nat := [914, 783, 847, 417, 335, 99, 616, 73, 597, 306, 331, 51, 290, 35, 675, 616, 155, 636, 423]
theorem unit28_0 : window 1009 0 8 f28 g28 a28 b28 = true := by decide
theorem unit28_8 : window 1009 8 8 f28 g28 a28 b28 = true := by decide
theorem unit28_16 : window 1009 16 8 f28 g28 a28 b28 = true := by decide
theorem unit28_24 : window 1009 24 8 f28 g28 a28 b28 = true := by decide
theorem unit28_32 : window 1009 32 5 f28 g28 a28 b28 = true := by decide
def f29 : List Nat := [101, 859, 559, 731, 844, 864, 636, 506, 270, 98, 979, 789, 389, 99, 281, 939, 996, 797, 345, 357, 855, 407, 408, 893, 971, 896, 465, 648, 569, 552, 452, 1003, 222, 946, 859, 506, 749, 698, 685, 991, 215, 648, 423, 154, 375, 261, 730, 426, 67, 652, 810, 516, 672, 765, 758, 780, 245, 88, 230, 896, 380, 1]
def g29 : List Nat := [228, 688, 585, 896, 697, 694, 250, 643, 492, 147, 271, 836, 442, 518, 692, 470, 351, 495, 631, 51, 530, 432, 851, 1, 691, 17, 65, 454, 144, 193, 869, 819, 849, 537, 235, 246, 91, 413, 288, 230, 878, 796, 333, 226, 510, 214, 331, 667, 476, 933, 580, 337, 153, 343, 24, 62, 999, 611, 16, 833, 1]
def a29 : List Nat := [104, 532, 924, 177, 867, 622, 764, 788, 403, 650, 46, 786, 825, 86, 627, 13, 836, 428, 244, 960, 115, 493, 981, 60, 997, 692, 491, 607, 463, 581, 979, 4, 801, 368, 463, 624, 517, 718, 280, 896, 449, 816, 962, 886, 300, 146, 550, 391, 354, 874, 490, 302, 936, 943, 469, 284, 587, 46, 948, 428]
def b29 : List Nat := [870, 323, 28, 348, 411, 543, 123, 33, 871, 28, 581, 948, 90, 425, 184, 758, 90, 114, 140, 338, 476, 404, 79, 94, 116, 666, 794, 306, 914, 69, 614, 741, 882, 724, 62, 57, 510, 565, 520, 334, 541, 670, 491, 375, 346, 407, 767, 269, 729, 512, 95, 899, 19, 1000, 680, 504, 282, 175, 503, 217, 581]
theorem unit29_0 : window 1009 0 8 f29 g29 a29 b29 = true := by decide
theorem unit29_8 : window 1009 8 8 f29 g29 a29 b29 = true := by decide
theorem unit29_16 : window 1009 16 8 f29 g29 a29 b29 = true := by decide
theorem unit29_24 : window 1009 24 8 f29 g29 a29 b29 = true := by decide
theorem unit29_32 : window 1009 32 8 f29 g29 a29 b29 = true := by decide
theorem unit29_40 : window 1009 40 8 f29 g29 a29 b29 = true := by decide
theorem unit29_48 : window 1009 48 8 f29 g29 a29 b29 = true := by decide
theorem unit29_56 : window 1009 56 8 f29 g29 a29 b29 = true := by decide
theorem unit29_64 : window 1009 64 8 f29 g29 a29 b29 = true := by decide
theorem unit29_72 : window 1009 72 8 f29 g29 a29 b29 = true := by decide
theorem unit29_80 : window 1009 80 8 f29 g29 a29 b29 = true := by decide
theorem unit29_88 : window 1009 88 8 f29 g29 a29 b29 = true := by decide
theorem unit29_96 : window 1009 96 8 f29 g29 a29 b29 = true := by decide
theorem unit29_104 : window 1009 104 8 f29 g29 a29 b29 = true := by decide
theorem unit29_112 : window 1009 112 8 f29 g29 a29 b29 = true := by decide
theorem unit29_120 : window 1009 120 1 f29 g29 a29 b29 = true := by decide
end RKCert.Portable.SDIRK9ThirdZeroSignedParameter
end
