module

public import Init

set_option maxRecDepth 32768

/-! Every nonconstant residue-field veto has a finite polynomial Bézout receipt.
    The physical projection and field transfer are source proofs. -/
@[expose] public section
namespace RKCert.Portable.SDIRK9ThirdFreeMatchFibres
def value (f : List Nat) (x p : Nat) : Nat := f.foldr (fun a v => (a+x*v)%p) 0
def window (p lo n : Nat) (f g a b : List Nat) : Bool :=
  (List.range n).all fun i =>
    let x := lo+i
    (value f x p*value a x p+value g x p*value b x p)%p == 1
def f0 : List Nat := [150, 1]
def g0 : List Nat := [1]
def a0 : List Nat := []
def b0 : List Nat := [1]
theorem unit0_0 : window 233 0 1 f0 g0 a0 b0 = true := by decide
def f1 : List Nat := [126, 162, 33, 1]
def g1 : List Nat := [186, 151, 1]
def a1 : List Nat := [170, 59]
def b1 : List Nat := [74, 35, 174]
theorem unit1_0 : window 233 0 5 f1 g1 a1 b1 = true := by decide
def f2 : List Nat := [114, 60, 29, 36, 177, 104, 86, 159, 104, 160, 162, 148, 4, 98, 77, 27, 8, 141, 134, 1]
def g2 : List Nat := [156, 42, 124, 47, 176, 1, 202, 204, 155, 175, 164, 79, 20, 48, 165, 68, 191, 171, 1]
def a2 : List Nat := [34, 168, 200, 194, 42, 195, 92, 232, 132, 82, 177, 111, 187, 181, 34, 67, 86, 23]
def b2 : List Nat := [129, 161, 109, 139, 58, 5, 35, 68, 17, 196, 169, 3, 52, 113, 75, 155, 175, 66, 210]
theorem unit2_0 : window 233 0 8 f2 g2 a2 b2 = true := by decide
theorem unit2_8 : window 233 8 8 f2 g2 a2 b2 = true := by decide
theorem unit2_16 : window 233 16 8 f2 g2 a2 b2 = true := by decide
theorem unit2_24 : window 233 24 8 f2 g2 a2 b2 = true := by decide
theorem unit2_32 : window 233 32 5 f2 g2 a2 b2 = true := by decide
def f3 : List Nat := [53, 131, 49, 159, 92, 19, 45, 109, 53, 172, 143, 31, 23, 5, 122, 227, 173, 165, 102, 196, 150, 227, 137, 20, 138, 223, 28, 1]
def g3 : List Nat := [154, 180, 63, 139, 74, 39, 28, 181, 120, 111, 222, 125, 211, 72, 123, 68, 220, 56, 76, 11, 187, 37, 117, 107, 109, 166, 1]
def a3 : List Nat := [62, 182, 103, 156, 179, 141, 204, 37, 132, 12, 173, 178, 115, 169, 109, 129, 78, 174, 17, 63, 110, 204, 87, 127, 155, 210]
def b3 : List Nat := [192, 102, 205, 140, 89, 145, 195, 92, 42, 63, 36, 113, 105, 202, 199, 186, 135, 31, 170, 210, 185, 197, 85, 13, 190, 166, 23]
theorem unit3_0 : window 233 0 8 f3 g3 a3 b3 = true := by decide
theorem unit3_8 : window 233 8 8 f3 g3 a3 b3 = true := by decide
theorem unit3_16 : window 233 16 8 f3 g3 a3 b3 = true := by decide
theorem unit3_24 : window 233 24 8 f3 g3 a3 b3 = true := by decide
theorem unit3_32 : window 233 32 8 f3 g3 a3 b3 = true := by decide
theorem unit3_40 : window 233 40 8 f3 g3 a3 b3 = true := by decide
theorem unit3_48 : window 233 48 5 f3 g3 a3 b3 = true := by decide
def f4 : List Nat := [37, 1]
def g4 : List Nat := [1]
def a4 : List Nat := []
def b4 : List Nat := [1]
theorem unit4_0 : window 233 0 1 f4 g4 a4 b4 = true := by decide
def f5 : List Nat := [78, 121, 170, 84, 99, 167, 49, 191, 4, 86, 133, 124, 127, 123, 1]
def g5 : List Nat := [226, 26, 25, 5, 192, 201, 51, 182, 150, 155, 125, 37, 153, 1]
def a5 : List Nat := [93, 194, 230, 199, 23, 113, 180, 108, 166, 86, 181, 35, 214]
def b5 : List Nat := [204, 100, 88, 2, 74, 157, 224, 101, 140, 232, 195, 84, 94, 19]
theorem unit5_0 : window 233 0 8 f5 g5 a5 b5 = true := by decide
theorem unit5_8 : window 233 8 8 f5 g5 a5 b5 = true := by decide
theorem unit5_16 : window 233 16 8 f5 g5 a5 b5 = true := by decide
theorem unit5_24 : window 233 24 3 f5 g5 a5 b5 = true := by decide
def f6 : List Nat := [121, 103, 108, 84, 108, 48, 7, 124, 42, 72, 204, 137, 92, 171, 128, 90, 1]
def g6 : List Nat := [21, 205, 5, 74, 5, 164, 0, 186, 24, 41, 67, 178, 43, 31, 69, 1]
def a6 : List Nat := [61, 112, 180, 111, 15, 90, 231, 170, 86, 208, 65, 60, 191, 199, 39]
def b6 : List Nat := [48, 229, 58, 163, 229, 141, 53, 1, 218, 19, 136, 90, 12, 127, 147, 194]
theorem unit6_0 : window 233 0 8 f6 g6 a6 b6 = true := by decide
theorem unit6_8 : window 233 8 8 f6 g6 a6 b6 = true := by decide
theorem unit6_16 : window 233 16 8 f6 g6 a6 b6 = true := by decide
theorem unit6_24 : window 233 24 7 f6 g6 a6 b6 = true := by decide
def f7 : List Nat := [196, 173, 119, 168, 1, 211, 189, 4, 161, 11, 53, 78, 231, 115, 108, 105, 95, 127, 122, 1]
def g7 : List Nat := [202, 8, 207, 170, 161, 128, 15, 228, 155, 168, 216, 83, 38, 227, 26, 217, 71, 206, 1]
def a7 : List Nat := [78, 5, 71, 124, 224, 199, 67, 21, 76, 68, 119, 40, 61, 161, 59, 16, 40, 57]
def b7 : List Nat := [200, 45, 109, 11, 195, 29, 212, 54, 130, 121, 8, 6, 69, 123, 76, 161, 113, 88, 176]
theorem unit7_0 : window 233 0 8 f7 g7 a7 b7 = true := by decide
theorem unit7_8 : window 233 8 8 f7 g7 a7 b7 = true := by decide
theorem unit7_16 : window 233 16 8 f7 g7 a7 b7 = true := by decide
theorem unit7_24 : window 233 24 8 f7 g7 a7 b7 = true := by decide
theorem unit7_32 : window 233 32 5 f7 g7 a7 b7 = true := by decide
def f8 : List Nat := [97, 1]
def g8 : List Nat := [1]
def a8 : List Nat := []
def b8 : List Nat := [1]
theorem unit8_0 : window 233 0 1 f8 g8 a8 b8 = true := by decide
def f9 : List Nat := [176, 1]
def g9 : List Nat := [1]
def a9 : List Nat := []
def b9 : List Nat := [1]
theorem unit9_0 : window 233 0 1 f9 g9 a9 b9 = true := by decide
def f10 : List Nat := [181, 1]
def g10 : List Nat := [1]
def a10 : List Nat := []
def b10 : List Nat := [1]
theorem unit10_0 : window 233 0 1 f10 g10 a10 b10 = true := by decide
def f11 : List Nat := [33, 193, 1]
def g11 : List Nat := [135, 1]
def a11 : List Nat := [192]
def b11 : List Nat := [48, 41]
theorem unit11_0 : window 233 0 3 f11 g11 a11 b11 = true := by decide
def f12 : List Nat := [89, 108, 43, 77, 1]
def g12 : List Nat := [3, 150, 211, 1]
def a12 : List Nat := [155, 133, 209]
def b12 : List Nat := [62, 34, 146, 24]
theorem unit12_0 : window 233 0 7 f12 g12 a12 b12 = true := by decide
def f13 : List Nat := [49, 133, 114, 37, 186, 96, 126, 221, 159, 191, 145, 53, 130, 2, 91, 127, 146, 59, 1]
def g13 : List Nat := [2, 30, 136, 109, 187, 143, 44, 153, 66, 19, 69, 199, 94, 114, 135, 158, 15, 1]
def a13 : List Nat := [169, 68, 55, 43, 203, 57, 115, 69, 232, 160, 230, 229, 226, 24, 70, 219, 177]
def b13 : List Nat := [54, 149, 143, 211, 171, 76, 128, 131, 135, 160, 115, 122, 73, 73, 40, 194, 148, 56]
theorem unit13_0 : window 233 0 8 f13 g13 a13 b13 = true := by decide
theorem unit13_8 : window 233 8 8 f13 g13 a13 b13 = true := by decide
theorem unit13_16 : window 233 16 8 f13 g13 a13 b13 = true := by decide
theorem unit13_24 : window 233 24 8 f13 g13 a13 b13 = true := by decide
theorem unit13_32 : window 233 32 3 f13 g13 a13 b13 = true := by decide
def f14 : List Nat := [102, 20, 173, 208, 176, 196, 66, 155, 43, 193, 61, 103, 11, 107, 23, 153, 186, 130, 113, 129, 227, 51, 86, 1]
def g14 : List Nat := [150, 76, 9, 152, 46, 55, 181, 59, 49, 216, 96, 229, 108, 222, 107, 81, 214, 168, 98, 122, 6, 227, 1]
def a14 : List Nat := [85, 21, 156, 105, 158, 50, 113, 35, 70, 37, 152, 13, 109, 217, 68, 51, 98, 16, 136, 0, 113, 168]
def b14 : List Nat := [9, 4, 154, 62, 212, 42, 90, 94, 99, 227, 49, 213, 230, 48, 147, 188, 189, 73, 109, 106, 216, 42, 65]
theorem unit14_0 : window 233 0 8 f14 g14 a14 b14 = true := by decide
theorem unit14_8 : window 233 8 8 f14 g14 a14 b14 = true := by decide
theorem unit14_16 : window 233 16 8 f14 g14 a14 b14 = true := by decide
theorem unit14_24 : window 233 24 8 f14 g14 a14 b14 = true := by decide
theorem unit14_32 : window 233 32 8 f14 g14 a14 b14 = true := by decide
theorem unit14_40 : window 233 40 5 f14 g14 a14 b14 = true := by decide
def f15 : List Nat := [72, 1]
def g15 : List Nat := [1]
def a15 : List Nat := []
def b15 : List Nat := [1]
theorem unit15_0 : window 233 0 1 f15 g15 a15 b15 = true := by decide
def f16 : List Nat := [86, 59, 152, 218, 152, 183, 36, 2, 22, 142, 144, 59, 135, 189, 26, 11, 149, 65, 186, 58, 176, 224, 13, 137, 230, 47, 7, 151, 111, 19, 165, 185, 64, 105, 85, 34, 195, 103, 216, 173, 168, 183, 105, 106, 33, 3, 20, 228, 122, 188, 99, 156, 224, 50, 181, 140, 101, 220, 43, 107, 54, 69, 155, 216, 197, 204, 1, 27, 43, 1]
def g16 : List Nat := [223, 8, 27, 93, 64, 58, 48, 80, 136, 123, 159, 9, 146, 168, 9, 230, 112, 132, 196, 18, 203, 157, 65, 2, 110, 154, 56, 92, 95, 163, 221, 41, 99, 186, 32, 10, 211, 38, 138, 194, 71, 87, 68, 67, 218, 17, 111, 7, 6, 219, 59, 144, 201, 129, 38, 30, 198, 149, 187, 130, 160, 101, 198, 171, 55, 95, 36, 118, 1]
def a16 : List Nat := [63, 190, 29, 56, 209, 46, 104, 29, 15, 206, 123, 204, 185, 145, 126, 6, 162, 164, 33, 188, 209, 174, 164, 140, 14, 95, 23, 138, 44, 188, 155, 101, 206, 39, 72, 179, 60, 99, 25, 67, 179, 196, 118, 139, 43, 69, 55, 38, 101, 126, 190, 152, 195, 34, 185, 205, 160, 172, 159, 0, 204, 33, 45, 32, 121, 106, 65, 5]
def b16 : List Nat := [99, 151, 223, 60, 11, 197, 67, 126, 219, 58, 212, 32, 6, 75, 186, 232, 201, 130, 123, 214, 136, 94, 188, 45, 228, 43, 24, 55, 163, 99, 4, 19, 57, 168, 142, 14, 201, 190, 201, 87, 80, 112, 147, 19, 152, 46, 192, 231, 35, 121, 214, 4, 16, 170, 41, 202, 196, 197, 224, 207, 42, 110, 209, 14, 213, 90, 174, 77, 228]
theorem unit16_0 : window 233 0 8 f16 g16 a16 b16 = true := by decide
theorem unit16_8 : window 233 8 8 f16 g16 a16 b16 = true := by decide
theorem unit16_16 : window 233 16 8 f16 g16 a16 b16 = true := by decide
theorem unit16_24 : window 233 24 8 f16 g16 a16 b16 = true := by decide
theorem unit16_32 : window 233 32 8 f16 g16 a16 b16 = true := by decide
theorem unit16_40 : window 233 40 8 f16 g16 a16 b16 = true := by decide
theorem unit16_48 : window 233 48 8 f16 g16 a16 b16 = true := by decide
theorem unit16_56 : window 233 56 8 f16 g16 a16 b16 = true := by decide
theorem unit16_64 : window 233 64 8 f16 g16 a16 b16 = true := by decide
theorem unit16_72 : window 233 72 8 f16 g16 a16 b16 = true := by decide
theorem unit16_80 : window 233 80 8 f16 g16 a16 b16 = true := by decide
theorem unit16_88 : window 233 88 8 f16 g16 a16 b16 = true := by decide
theorem unit16_96 : window 233 96 8 f16 g16 a16 b16 = true := by decide
theorem unit16_104 : window 233 104 8 f16 g16 a16 b16 = true := by decide
theorem unit16_112 : window 233 112 8 f16 g16 a16 b16 = true := by decide
theorem unit16_120 : window 233 120 8 f16 g16 a16 b16 = true := by decide
theorem unit16_128 : window 233 128 8 f16 g16 a16 b16 = true := by decide
theorem unit16_136 : window 233 136 1 f16 g16 a16 b16 = true := by decide
def f17 : List Nat := [29, 147, 214, 143, 78, 36, 1]
def g17 : List Nat := [37, 57, 5, 18, 167, 1]
def a17 : List Nat := [102, 200, 185, 24, 142]
def b17 : List Nat := [109, 158, 133, 86, 171, 91]
theorem unit17_0 : window 233 0 8 f17 g17 a17 b17 = true := by decide
theorem unit17_8 : window 233 8 3 f17 g17 a17 b17 = true := by decide
def f18 : List Nat := [153, 219, 118, 112, 102, 133, 145, 138, 107, 44, 30, 50, 92, 158, 204, 149, 45, 140, 16, 16, 33, 151, 194, 34, 1]
def g18 : List Nat := [99, 151, 197, 112, 215, 53, 225, 155, 8, 111, 134, 164, 54, 214, 120, 144, 99, 187, 114, 110, 51, 212, 134, 1]
def a18 : List Nat := [62, 203, 113, 84, 137, 166, 134, 97, 72, 32, 106, 28, 132, 180, 23, 193, 15, 20, 120, 82, 110, 214, 207]
def b18 : List Nat := [76, 31, 10, 16, 156, 136, 221, 208, 74, 55, 194, 51, 89, 11, 122, 7, 69, 124, 7, 22, 160, 150, 215, 26]
theorem unit18_0 : window 233 0 8 f18 g18 a18 b18 = true := by decide
theorem unit18_8 : window 233 8 8 f18 g18 a18 b18 = true := by decide
theorem unit18_16 : window 233 16 8 f18 g18 a18 b18 = true := by decide
theorem unit18_24 : window 233 24 8 f18 g18 a18 b18 = true := by decide
theorem unit18_32 : window 233 32 8 f18 g18 a18 b18 = true := by decide
theorem unit18_40 : window 233 40 7 f18 g18 a18 b18 = true := by decide
def f19 : List Nat := [539, 1]
def g19 : List Nat := [1]
def a19 : List Nat := []
def b19 : List Nat := [1]
theorem unit19_0 : window 1009 0 1 f19 g19 a19 b19 = true := by decide
def f20 : List Nat := [535, 864, 966, 810, 982, 1]
def g20 : List Nat := [278, 183, 708, 140, 1]
def a20 : List Nat := [177, 609, 439, 892]
def b20 : List Nat := [770, 671, 952, 202, 117]
theorem unit20_0 : window 1009 0 8 f20 g20 a20 b20 = true := by decide
theorem unit20_8 : window 1009 8 1 f20 g20 a20 b20 = true := by decide
def f21 : List Nat := [930, 708, 769, 953, 181, 473, 708, 266, 466, 860, 215, 227, 920, 138, 966, 270, 837, 53, 938, 696, 643, 806, 973, 932, 519, 820, 341, 280, 799, 222, 565, 722, 353, 534, 176, 880, 473, 61, 690, 666, 404, 83, 324, 692, 1]
def g21 : List Nat := [406, 881, 527, 183, 554, 757, 967, 797, 535, 70, 527, 345, 112, 470, 66, 248, 978, 729, 308, 172, 345, 599, 517, 148, 362, 421, 440, 508, 805, 372, 232, 461, 891, 472, 545, 69, 124, 923, 260, 93, 412, 453, 203, 1]
def a21 : List Nat := [950, 311, 812, 446, 609, 592, 145, 120, 879, 187, 695, 562, 963, 931, 876, 765, 490, 354, 25, 765, 788, 748, 163, 948, 520, 5, 305, 536, 9, 142, 528, 36, 53, 84, 928, 960, 463, 987, 514, 21, 129, 619, 156]
def b21 : List Nat := [749, 238, 550, 871, 225, 43, 721, 819, 257, 976, 979, 994, 895, 377, 386, 173, 448, 145, 143, 199, 646, 728, 770, 480, 806, 805, 469, 196, 322, 555, 743, 755, 581, 228, 882, 57, 549, 996, 959, 114, 917, 353, 790, 853]
theorem unit21_0 : window 1009 0 8 f21 g21 a21 b21 = true := by decide
theorem unit21_8 : window 1009 8 8 f21 g21 a21 b21 = true := by decide
theorem unit21_16 : window 1009 16 8 f21 g21 a21 b21 = true := by decide
theorem unit21_24 : window 1009 24 8 f21 g21 a21 b21 = true := by decide
theorem unit21_32 : window 1009 32 8 f21 g21 a21 b21 = true := by decide
theorem unit21_40 : window 1009 40 8 f21 g21 a21 b21 = true := by decide
theorem unit21_48 : window 1009 48 8 f21 g21 a21 b21 = true := by decide
theorem unit21_56 : window 1009 56 8 f21 g21 a21 b21 = true := by decide
theorem unit21_64 : window 1009 64 8 f21 g21 a21 b21 = true := by decide
theorem unit21_72 : window 1009 72 8 f21 g21 a21 b21 = true := by decide
theorem unit21_80 : window 1009 80 7 f21 g21 a21 b21 = true := by decide
def f22 : List Nat := [577, 1]
def g22 : List Nat := [1]
def a22 : List Nat := []
def b22 : List Nat := [1]
theorem unit22_0 : window 1009 0 1 f22 g22 a22 b22 = true := by decide
def f23 : List Nat := [387, 288, 726, 775, 283, 723, 658, 123, 1]
def g23 : List Nat := [369, 690, 318, 406, 228, 706, 220, 1]
def a23 : List Nat := [151, 219, 128, 33, 309, 480, 371]
def b23 : List Nat := [85, 199, 27, 243, 343, 975, 192, 638]
theorem unit23_0 : window 1009 0 8 f23 g23 a23 b23 = true := by decide
theorem unit23_8 : window 1009 8 7 f23 g23 a23 b23 = true := by decide
def f24 : List Nat := [642, 454, 811, 63, 784, 71, 62, 609, 896, 987, 818, 627, 1]
def g24 : List Nat := [392, 907, 763, 65, 200, 406, 564, 774, 869, 726, 15, 1]
def a24 : List Nat := [346, 321, 621, 455, 1004, 345, 831, 214, 43, 242, 271]
def b24 : List Nat := [100, 680, 395, 962, 526, 424, 210, 32, 33, 55, 391, 738]
theorem unit24_0 : window 1009 0 8 f24 g24 a24 b24 = true := by decide
theorem unit24_8 : window 1009 8 8 f24 g24 a24 b24 = true := by decide
theorem unit24_16 : window 1009 16 7 f24 g24 a24 b24 = true := by decide
def f25 : List Nat := [271, 935, 771, 149, 145, 369, 958, 778, 977, 194, 681, 262, 472, 1]
def g25 : List Nat := [287, 969, 397, 802, 480, 694, 403, 897, 131, 51, 172, 694, 1]
def a25 : List Nat := [641, 785, 56, 70, 891, 21, 35, 952, 953, 16, 427, 877]
def b25 : List Nat := [126, 92, 45, 254, 553, 501, 301, 446, 258, 208, 285, 539, 132]
theorem unit25_0 : window 1009 0 8 f25 g25 a25 b25 = true := by decide
theorem unit25_8 : window 1009 8 8 f25 g25 a25 b25 = true := by decide
theorem unit25_16 : window 1009 16 8 f25 g25 a25 b25 = true := by decide
theorem unit25_24 : window 1009 24 1 f25 g25 a25 b25 = true := by decide
def f26 : List Nat := [969, 1, 143, 497, 682, 884, 274, 491, 979, 680, 818, 239, 422, 134, 502, 577, 1]
def g26 : List Nat := [321, 89, 308, 846, 912, 866, 184, 505, 836, 621, 38, 645, 52, 293, 537, 1]
def a26 : List Nat := [308, 339, 767, 307, 867, 617, 346, 215, 111, 284, 141, 60, 754, 434, 462]
def b26 : List Nat := [359, 715, 147, 586, 527, 111, 179, 867, 203, 278, 276, 961, 877, 599, 257, 547]
theorem unit26_0 : window 1009 0 8 f26 g26 a26 b26 = true := by decide
theorem unit26_8 : window 1009 8 8 f26 g26 a26 b26 = true := by decide
theorem unit26_16 : window 1009 16 8 f26 g26 a26 b26 = true := by decide
theorem unit26_24 : window 1009 24 7 f26 g26 a26 b26 = true := by decide
def f27 : List Nat := [780, 37, 1]
def g27 : List Nat := [745, 1]
def a27 : List Nat := [655]
def b27 : List Nat := [609, 354]
theorem unit27_0 : window 1009 0 3 f27 g27 a27 b27 = true := by decide
def f28 : List Nat := [862, 942, 608, 610, 672, 910, 516, 60, 171, 481, 499, 747, 781, 1]
def g28 : List Nat := [387, 298, 104, 653, 733, 343, 900, 224, 727, 102, 445, 508, 1]
def a28 : List Nat := [159, 415, 848, 877, 989, 919, 59, 246, 975, 882, 1006, 599]
def b28 : List Nat := [926, 150, 210, 467, 462, 924, 289, 662, 10, 615, 396, 943, 410]
theorem unit28_0 : window 1009 0 8 f28 g28 a28 b28 = true := by decide
theorem unit28_8 : window 1009 8 8 f28 g28 a28 b28 = true := by decide
theorem unit28_16 : window 1009 16 8 f28 g28 a28 b28 = true := by decide
theorem unit28_24 : window 1009 24 1 f28 g28 a28 b28 = true := by decide
def f29 : List Nat := [565, 424, 815, 336, 800, 888, 101, 232, 928, 892, 716, 699, 565, 425, 508, 709, 493, 1]
def g29 : List Nat := [204, 555, 77, 13, 9, 757, 671, 744, 511, 216, 882, 350, 129, 407, 61, 610, 1]
def a29 : List Nat := [766, 359, 776, 332, 349, 442, 487, 110, 55, 146, 597, 121, 921, 528, 58, 516]
def b29 : List Nat := [950, 156, 819, 694, 854, 139, 616, 168, 141, 660, 219, 420, 914, 2, 386, 783, 493]
theorem unit29_0 : window 1009 0 8 f29 g29 a29 b29 = true := by decide
theorem unit29_8 : window 1009 8 8 f29 g29 a29 b29 = true := by decide
theorem unit29_16 : window 1009 16 8 f29 g29 a29 b29 = true := by decide
theorem unit29_24 : window 1009 24 8 f29 g29 a29 b29 = true := by decide
theorem unit29_32 : window 1009 32 1 f29 g29 a29 b29 = true := by decide
def f30 : List Nat := [769, 128, 472, 193, 563, 377, 884, 630, 827, 997, 416, 665, 359, 551, 475, 777, 944, 670, 1]
def g30 : List Nat := [217, 27, 257, 731, 373, 384, 276, 335, 815, 356, 946, 187, 864, 602, 812, 865, 588, 1]
def a30 : List Nat := [154, 933, 161, 131, 650, 964, 476, 984, 275, 614, 479, 962, 306, 878, 631, 654, 766]
def b30 : List Nat := [719, 647, 760, 106, 341, 205, 402, 2, 680, 157, 821, 693, 490, 901, 156, 273, 101, 243]
theorem unit30_0 : window 1009 0 8 f30 g30 a30 b30 = true := by decide
theorem unit30_8 : window 1009 8 8 f30 g30 a30 b30 = true := by decide
theorem unit30_16 : window 1009 16 8 f30 g30 a30 b30 = true := by decide
theorem unit30_24 : window 1009 24 8 f30 g30 a30 b30 = true := by decide
theorem unit30_32 : window 1009 32 3 f30 g30 a30 b30 = true := by decide
def f31 : List Nat := [513, 651, 1]
def g31 : List Nat := [332, 1]
def a31 : List Nat := [754]
def b31 : List Nat := [625, 255]
theorem unit31_0 : window 1009 0 3 f31 g31 a31 b31 = true := by decide
def f32 : List Nat := [53, 36, 510, 948, 860, 658, 18, 604, 398, 151, 473, 818, 770, 393, 242, 791, 861, 202, 546, 963, 890, 907, 525, 215, 972, 611, 932, 825, 12, 371, 429, 204, 496, 706, 840, 428, 274, 146, 925, 936, 756, 555, 680, 540, 435, 983, 746, 189, 550, 804, 466, 234, 897, 308, 775, 527, 931, 192, 12, 879, 182, 26, 187, 900, 911, 501, 46, 489, 1]
def g32 : List Nat := [187, 979, 942, 871, 921, 505, 29, 489, 305, 463, 595, 313, 32, 506, 547, 955, 317, 691, 976, 214, 520, 127, 202, 976, 224, 241, 753, 809, 177, 728, 886, 229, 427, 362, 294, 782, 231, 84, 677, 503, 873, 704, 444, 509, 188, 716, 433, 99, 354, 231, 939, 890, 42, 435, 412, 83, 8, 488, 197, 420, 254, 396, 567, 791, 170, 277, 64, 1]
def a32 : List Nat := [372, 336, 972, 258, 320, 484, 192, 184, 375, 131, 591, 811, 521, 69, 183, 514, 989, 1005, 730, 54, 611, 639, 304, 638, 980, 231, 637, 439, 620, 646, 318, 891, 596, 650, 201, 471, 1003, 583, 217, 241, 834, 701, 950, 721, 963, 251, 446, 688, 346, 935, 106, 201, 673, 253, 484, 797, 789, 55, 256, 6, 928, 586, 80, 131, 649, 367, 502]
def b32 : List Nat := [364, 334, 448, 538, 470, 623, 38, 449, 247, 698, 501, 748, 215, 417, 122, 184, 868, 332, 699, 205, 430, 774, 46, 567, 177, 329, 470, 861, 75, 775, 791, 295, 474, 317, 606, 989, 564, 481, 969, 750, 846, 799, 269, 502, 975, 130, 943, 780, 185, 206, 288, 27, 300, 729, 949, 600, 269, 502, 894, 73, 982, 624, 813, 482, 838, 310, 191, 507]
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
theorem unit32_80 : window 1009 80 8 f32 g32 a32 b32 = true := by decide
theorem unit32_88 : window 1009 88 8 f32 g32 a32 b32 = true := by decide
theorem unit32_96 : window 1009 96 8 f32 g32 a32 b32 = true := by decide
theorem unit32_104 : window 1009 104 8 f32 g32 a32 b32 = true := by decide
theorem unit32_112 : window 1009 112 8 f32 g32 a32 b32 = true := by decide
theorem unit32_120 : window 1009 120 8 f32 g32 a32 b32 = true := by decide
theorem unit32_128 : window 1009 128 7 f32 g32 a32 b32 = true := by decide
def f33 : List Nat := [946, 892, 87, 154, 396, 854, 979, 110, 661, 446, 308, 638, 812, 976, 298, 889, 856, 999, 46, 153, 620, 174, 456, 254, 107, 390, 842, 212, 357, 961, 1]
def g33 : List Nat := [42, 308, 121, 245, 330, 432, 909, 18, 550, 265, 180, 505, 888, 436, 99, 270, 159, 21, 409, 190, 209, 1003, 513, 957, 177, 956, 133, 132, 96, 1]
def a33 : List Nat := [865, 183, 820, 118, 951, 632, 140, 913, 698, 307, 96, 427, 670, 542, 655, 260, 878, 834, 40, 660, 969, 22, 334, 485, 978, 113, 995, 359, 585]
def b33 : List Nat := [769, 264, 289, 818, 504, 739, 962, 935, 722, 346, 109, 30, 911, 612, 630, 192, 148, 777, 993, 746, 188, 430, 225, 386, 308, 603, 242, 900, 134, 424]
theorem unit33_0 : window 1009 0 8 f33 g33 a33 b33 = true := by decide
theorem unit33_8 : window 1009 8 8 f33 g33 a33 b33 = true := by decide
theorem unit33_16 : window 1009 16 8 f33 g33 a33 b33 = true := by decide
theorem unit33_24 : window 1009 24 8 f33 g33 a33 b33 = true := by decide
theorem unit33_32 : window 1009 32 8 f33 g33 a33 b33 = true := by decide
theorem unit33_40 : window 1009 40 8 f33 g33 a33 b33 = true := by decide
theorem unit33_48 : window 1009 48 8 f33 g33 a33 b33 = true := by decide
theorem unit33_56 : window 1009 56 3 f33 g33 a33 b33 = true := by decide
end RKCert.Portable.SDIRK9ThirdFreeMatchFibres
end
