module

public import Init

set_option maxRecDepth 32768

/-! Every nonconstant residue-field veto has a finite polynomial Bézout receipt.
    The physical projection and field transfer are source proofs. -/
@[expose] public section
namespace RKCert.Portable.SDIRK9ThirdFifthMatchedEarlier
def value (f : List Nat) (x p : Nat) : Nat := f.foldr (fun a v => (a+x*v)%p) 0
def window (p lo n : Nat) (f g a b : List Nat) : Bool :=
  (List.range n).all fun i =>
    let x := lo+i
    (value f x p*value a x p+value g x p*value b x p)%p == 1
def f0 : List Nat := [17, 1]
def g0 : List Nat := [1]
def a0 : List Nat := []
def b0 : List Nat := [1]
theorem unit0_0 : window 233 0 1 f0 g0 a0 b0 = true := by decide
def f1 : List Nat := [59, 1]
def g1 : List Nat := [1]
def a1 : List Nat := []
def b1 : List Nat := [1]
theorem unit1_0 : window 233 0 1 f1 g1 a1 b1 = true := by decide
def f2 : List Nat := [179, 164, 1]
def g2 : List Nat := [106, 1]
def a2 : List Nat := [144]
def b2 : List Nat := [36, 89]
theorem unit2_0 : window 233 0 3 f2 g2 a2 b2 = true := by decide
def f3 : List Nat := [211, 73, 95, 18, 199, 17, 26, 85, 177, 127, 231, 134, 49, 108, 0, 177, 22, 196, 55, 66, 193, 187, 102, 222, 179, 1]
def g3 : List Nat := [62, 169, 45, 220, 96, 53, 214, 30, 190, 161, 184, 160, 101, 67, 47, 32, 107, 15, 110, 15, 195, 111, 75, 94, 1]
def a3 : List Nat := [224, 79, 170, 197, 159, 52, 92, 192, 209, 46, 184, 66, 149, 69, 196, 204, 18, 145, 154, 59, 61, 13, 59, 47]
def b3 : List Nat := [196, 147, 186, 13, 134, 208, 204, 19, 6, 223, 228, 80, 76, 227, 71, 138, 167, 147, 92, 166, 106, 163, 113, 140, 186]
theorem unit3_0 : window 233 0 8 f3 g3 a3 b3 = true := by decide
theorem unit3_8 : window 233 8 8 f3 g3 a3 b3 = true := by decide
theorem unit3_16 : window 233 16 8 f3 g3 a3 b3 = true := by decide
theorem unit3_24 : window 233 24 8 f3 g3 a3 b3 = true := by decide
theorem unit3_32 : window 233 32 8 f3 g3 a3 b3 = true := by decide
theorem unit3_40 : window 233 40 8 f3 g3 a3 b3 = true := by decide
theorem unit3_48 : window 233 48 1 f3 g3 a3 b3 = true := by decide
def f4 : List Nat := [1, 166, 137, 105, 129, 155, 172, 212, 102, 223, 189, 7, 93, 69, 107, 18, 100, 72, 111, 103, 82, 208, 89, 220, 160, 20, 114, 179, 194, 145, 161, 1]
def g4 : List Nat := [129, 4, 103, 89, 118, 110, 181, 49, 185, 140, 158, 167, 31, 95, 195, 48, 94, 65, 134, 161, 204, 98, 189, 106, 56, 162, 13, 114, 119, 161, 1]
def a4 : List Nat := [188, 85, 201, 15, 217, 214, 114, 59, 157, 10, 133, 222, 195, 97, 180, 208, 158, 102, 90, 231, 143, 214, 102, 68, 119, 206, 80, 96, 79, 20]
def b4 : List Nat := [13, 102, 66, 81, 218, 138, 200, 228, 195, 31, 123, 196, 1, 196, 191, 135, 53, 170, 99, 122, 17, 161, 6, 32, 70, 212, 8, 67, 83, 154, 213]
theorem unit4_0 : window 233 0 8 f4 g4 a4 b4 = true := by decide
theorem unit4_8 : window 233 8 8 f4 g4 a4 b4 = true := by decide
theorem unit4_16 : window 233 16 8 f4 g4 a4 b4 = true := by decide
theorem unit4_24 : window 233 24 8 f4 g4 a4 b4 = true := by decide
theorem unit4_32 : window 233 32 8 f4 g4 a4 b4 = true := by decide
theorem unit4_40 : window 233 40 8 f4 g4 a4 b4 = true := by decide
theorem unit4_48 : window 233 48 8 f4 g4 a4 b4 = true := by decide
theorem unit4_56 : window 233 56 5 f4 g4 a4 b4 = true := by decide
def f5 : List Nat := [18, 169, 104, 1]
def g5 : List Nat := [45, 106, 1]
def a5 : List Nat := [107, 97]
def b5 : List Nat := [9, 87, 136]
theorem unit5_0 : window 233 0 5 f5 g5 a5 b5 = true := by decide
def f6 : List Nat := [47, 109, 1, 1]
def g6 : List Nat := [200, 126, 1]
def a6 : List Nat := [45, 116]
def b6 : List Nat := [57, 9, 117]
theorem unit6_0 : window 233 0 5 f6 g6 a6 b6 = true := by decide
def f7 : List Nat := [52, 60, 12, 112, 171, 107, 31, 43, 75, 1]
def g7 : List Nat := [79, 37, 53, 218, 68, 11, 150, 12, 1]
def a7 : List Nat := [158, 124, 20, 60, 117, 217, 230, 11]
def b7 : List Nat := [188, 79, 86, 105, 203, 232, 145, 9, 222]
theorem unit7_0 : window 233 0 8 f7 g7 a7 b7 = true := by decide
theorem unit7_8 : window 233 8 8 f7 g7 a7 b7 = true := by decide
theorem unit7_16 : window 233 16 1 f7 g7 a7 b7 = true := by decide
def f8 : List Nat := [21, 203, 179, 101, 179, 227, 214, 33, 60, 96, 9, 148, 90, 10, 9, 124, 191, 1]
def g8 : List Nat := [144, 174, 160, 185, 41, 70, 110, 178, 82, 165, 12, 216, 174, 135, 142, 182, 1]
def a8 : List Nat := [136, 125, 50, 96, 110, 209, 227, 130, 156, 135, 131, 36, 118, 221, 207, 36]
def b8 : List Nat := [108, 166, 21, 143, 75, 113, 180, 223, 125, 65, 105, 170, 159, 21, 214, 168, 197]
theorem unit8_0 : window 233 0 8 f8 g8 a8 b8 = true := by decide
theorem unit8_8 : window 233 8 8 f8 g8 a8 b8 = true := by decide
theorem unit8_16 : window 233 16 8 f8 g8 a8 b8 = true := by decide
theorem unit8_24 : window 233 24 8 f8 g8 a8 b8 = true := by decide
theorem unit8_32 : window 233 32 1 f8 g8 a8 b8 = true := by decide
def f9 : List Nat := [36, 146, 175, 63, 189, 58, 211, 188, 159, 93, 62, 32, 223, 136, 144, 192, 113, 83, 7, 5, 54, 42, 69, 91, 12, 122, 101, 63, 1]
def g9 : List Nat := [186, 38, 105, 162, 191, 216, 188, 90, 64, 40, 61, 41, 184, 22, 181, 156, 144, 173, 156, 167, 61, 86, 88, 116, 145, 201, 27, 1]
def a9 : List Nat := [105, 11, 41, 196, 227, 128, 85, 136, 166, 60, 184, 108, 35, 179, 53, 68, 41, 86, 131, 204, 209, 78, 63, 77, 79, 158, 189]
def b9 : List Nat := [11, 51, 96, 183, 7, 78, 158, 34, 141, 104, 127, 102, 81, 111, 0, 34, 67, 14, 203, 174, 229, 24, 110, 110, 98, 189, 28, 44]
theorem unit9_0 : window 233 0 8 f9 g9 a9 b9 = true := by decide
theorem unit9_8 : window 233 8 8 f9 g9 a9 b9 = true := by decide
theorem unit9_16 : window 233 16 8 f9 g9 a9 b9 = true := by decide
theorem unit9_24 : window 233 24 8 f9 g9 a9 b9 = true := by decide
theorem unit9_32 : window 233 32 8 f9 g9 a9 b9 = true := by decide
theorem unit9_40 : window 233 40 8 f9 g9 a9 b9 = true := by decide
theorem unit9_48 : window 233 48 7 f9 g9 a9 b9 = true := by decide
def f10 : List Nat := [70, 166, 175, 91, 123, 1]
def g10 : List Nat := [219, 169, 15, 69, 1]
def a10 : List Nat := [226, 161, 23, 212]
def b10 : List Nat := [148, 112, 2, 179, 21]
theorem unit10_0 : window 233 0 8 f10 g10 a10 b10 = true := by decide
theorem unit10_8 : window 233 8 1 f10 g10 a10 b10 = true := by decide
def f11 : List Nat := [188, 229, 8, 90, 94, 226, 113, 74, 36, 94, 18, 37, 212, 192, 38, 64, 1]
def g11 : List Nat := [80, 204, 118, 52, 115, 27, 60, 105, 162, 52, 199, 14, 70, 206, 96, 1]
def a11 : List Nat := [212, 107, 0, 210, 25, 202, 200, 59, 163, 29, 197, 2, 219, 88, 126]
def b11 : List Nat := [128, 190, 138, 138, 228, 118, 218, 140, 76, 132, 169, 75, 61, 173, 216, 107]
theorem unit11_0 : window 233 0 8 f11 g11 a11 b11 = true := by decide
theorem unit11_8 : window 233 8 8 f11 g11 a11 b11 = true := by decide
theorem unit11_16 : window 233 16 8 f11 g11 a11 b11 = true := by decide
theorem unit11_24 : window 233 24 7 f11 g11 a11 b11 = true := by decide
def f12 : List Nat := [31, 114, 231, 144, 116, 47, 48, 33, 114, 151, 4, 211, 217, 211, 222, 36, 167, 10, 175, 173, 53, 179, 194, 208, 213, 49, 119, 80, 64, 74, 20, 22, 90, 198, 229, 164, 179, 196, 230, 1]
def g12 : List Nat := [161, 128, 189, 224, 56, 163, 23, 53, 38, 39, 100, 200, 70, 58, 73, 131, 68, 195, 108, 42, 4, 56, 214, 98, 110, 142, 114, 22, 151, 100, 27, 43, 201, 64, 78, 206, 123, 131, 1]
def a12 : List Nat := [140, 77, 100, 159, 96, 94, 56, 172, 71, 152, 141, 112, 128, 44, 88, 8, 125, 57, 218, 107, 94, 135, 0, 171, 95, 98, 83, 220, 188, 147, 224, 219, 176, 121, 169, 37, 141, 45]
def b12 : List Nat := [180, 125, 228, 193, 11, 127, 221, 0, 189, 102, 171, 19, 84, 202, 154, 73, 49, 79, 199, 120, 77, 106, 153, 210, 24, 131, 138, 180, 186, 203, 46, 221, 111, 89, 214, 54, 134, 64, 188]
theorem unit12_0 : window 233 0 8 f12 g12 a12 b12 = true := by decide
theorem unit12_8 : window 233 8 8 f12 g12 a12 b12 = true := by decide
theorem unit12_16 : window 233 16 8 f12 g12 a12 b12 = true := by decide
theorem unit12_24 : window 233 24 8 f12 g12 a12 b12 = true := by decide
theorem unit12_32 : window 233 32 8 f12 g12 a12 b12 = true := by decide
theorem unit12_40 : window 233 40 8 f12 g12 a12 b12 = true := by decide
theorem unit12_48 : window 233 48 8 f12 g12 a12 b12 = true := by decide
theorem unit12_56 : window 233 56 8 f12 g12 a12 b12 = true := by decide
theorem unit12_64 : window 233 64 8 f12 g12 a12 b12 = true := by decide
theorem unit12_72 : window 233 72 5 f12 g12 a12 b12 = true := by decide
def f13 : List Nat := [191, 106, 107, 195, 173, 217, 158, 13, 35, 55, 76, 215, 69, 86, 34, 141, 224, 47, 136, 17, 226, 42, 170, 89, 48, 173, 224, 38, 171, 171, 139, 70, 2, 72, 73, 58, 143, 31, 1]
def g13 : List Nat := [114, 139, 18, 1, 76, 73, 220, 3, 54, 81, 155, 40, 16, 37, 39, 41, 155, 5, 127, 111, 151, 223, 23, 65, 19, 33, 133, 63, 32, 46, 204, 27, 7, 53, 224, 140, 3, 1]
def a13 : List Nat := [171, 5, 167, 75, 98, 130, 88, 111, 134, 113, 158, 209, 76, 24, 83, 55, 161, 25, 227, 76, 93, 188, 45, 120, 175, 72, 200, 98, 185, 184, 25, 30, 162, 99, 170, 90, 208]
def b13 : List Nat := [16, 134, 35, 155, 71, 189, 53, 109, 1, 80, 56, 228, 170, 213, 211, 123, 139, 186, 124, 110, 184, 85, 171, 204, 159, 177, 196, 8, 217, 108, 91, 183, 74, 202, 22, 178, 144, 25]
theorem unit13_0 : window 233 0 8 f13 g13 a13 b13 = true := by decide
theorem unit13_8 : window 233 8 8 f13 g13 a13 b13 = true := by decide
theorem unit13_16 : window 233 16 8 f13 g13 a13 b13 = true := by decide
theorem unit13_24 : window 233 24 8 f13 g13 a13 b13 = true := by decide
theorem unit13_32 : window 233 32 8 f13 g13 a13 b13 = true := by decide
theorem unit13_40 : window 233 40 8 f13 g13 a13 b13 = true := by decide
theorem unit13_48 : window 233 48 8 f13 g13 a13 b13 = true := by decide
theorem unit13_56 : window 233 56 8 f13 g13 a13 b13 = true := by decide
theorem unit13_64 : window 233 64 8 f13 g13 a13 b13 = true := by decide
theorem unit13_72 : window 233 72 3 f13 g13 a13 b13 = true := by decide
def f14 : List Nat := [110, 155, 107, 95, 185, 42, 60, 163, 55, 178, 189, 70, 226, 218, 72, 197, 64, 81, 139, 74, 177, 29, 0, 30, 159, 162, 83, 37, 55, 193, 95, 41, 105, 4, 5, 89, 80, 166, 10, 45, 112, 139, 34, 107, 109, 136, 81, 93, 190, 58, 185, 46, 3, 167, 16, 220, 71, 38, 20, 231, 99, 22, 162, 127, 135, 45, 9, 133, 163, 198, 145, 183, 1]
def g14 : List Nat := [14, 66, 150, 106, 203, 169, 61, 145, 110, 170, 201, 59, 194, 153, 95, 218, 3, 6, 179, 96, 12, 172, 174, 168, 83, 161, 177, 169, 232, 218, 11, 156, 194, 10, 50, 211, 110, 217, 85, 132, 134, 170, 162, 75, 24, 176, 133, 66, 136, 192, 12, 185, 38, 78, 18, 178, 4, 186, 31, 199, 122, 53, 186, 202, 81, 186, 200, 102, 111, 210, 30, 1]
def a14 : List Nat := [73, 11, 143, 153, 176, 135, 201, 113, 204, 2, 143, 181, 187, 12, 56, 83, 202, 142, 132, 176, 174, 66, 2, 16, 229, 199, 29, 96, 13, 172, 53, 212, 20, 179, 134, 200, 28, 45, 197, 122, 88, 67, 80, 8, 213, 137, 226, 201, 130, 19, 38, 133, 147, 231, 96, 151, 125, 51, 58, 10, 124, 131, 132, 165, 110, 150, 102, 193, 105, 220, 34]
def b14 : List Nat := [9, 178, 157, 61, 14, 174, 141, 191, 208, 162, 77, 190, 226, 218, 144, 223, 177, 173, 202, 204, 229, 209, 19, 118, 98, 19, 76, 210, 193, 198, 58, 24, 150, 175, 206, 186, 192, 190, 10, 156, 57, 108, 160, 218, 48, 167, 198, 212, 27, 41, 196, 30, 224, 123, 61, 22, 132, 55, 170, 163, 232, 123, 178, 17, 46, 172, 109, 45, 45, 83, 170, 199]
theorem unit14_0 : window 233 0 8 f14 g14 a14 b14 = true := by decide
theorem unit14_8 : window 233 8 8 f14 g14 a14 b14 = true := by decide
theorem unit14_16 : window 233 16 8 f14 g14 a14 b14 = true := by decide
theorem unit14_24 : window 233 24 8 f14 g14 a14 b14 = true := by decide
theorem unit14_32 : window 233 32 8 f14 g14 a14 b14 = true := by decide
theorem unit14_40 : window 233 40 8 f14 g14 a14 b14 = true := by decide
theorem unit14_48 : window 233 48 8 f14 g14 a14 b14 = true := by decide
theorem unit14_56 : window 233 56 8 f14 g14 a14 b14 = true := by decide
theorem unit14_64 : window 233 64 8 f14 g14 a14 b14 = true := by decide
theorem unit14_72 : window 233 72 8 f14 g14 a14 b14 = true := by decide
theorem unit14_80 : window 233 80 8 f14 g14 a14 b14 = true := by decide
theorem unit14_88 : window 233 88 8 f14 g14 a14 b14 = true := by decide
theorem unit14_96 : window 233 96 8 f14 g14 a14 b14 = true := by decide
theorem unit14_104 : window 233 104 8 f14 g14 a14 b14 = true := by decide
theorem unit14_112 : window 233 112 8 f14 g14 a14 b14 = true := by decide
theorem unit14_120 : window 233 120 8 f14 g14 a14 b14 = true := by decide
theorem unit14_128 : window 233 128 8 f14 g14 a14 b14 = true := by decide
theorem unit14_136 : window 233 136 7 f14 g14 a14 b14 = true := by decide
def f15 : List Nat := [35, 1]
def g15 : List Nat := [1]
def a15 : List Nat := []
def b15 : List Nat := [1]
theorem unit15_0 : window 1009 0 1 f15 g15 a15 b15 = true := by decide
def f16 : List Nat := [949, 1]
def g16 : List Nat := [1]
def a16 : List Nat := []
def b16 : List Nat := [1]
theorem unit16_0 : window 1009 0 1 f16 g16 a16 b16 = true := by decide
def f17 : List Nat := [728, 933, 259, 630, 273, 612, 112, 77, 909, 857, 753, 1]
def g17 : List Nat := [374, 485, 711, 149, 756, 1, 718, 627, 728, 906, 1]
def a17 : List Nat := [632, 127, 408, 554, 688, 643, 96, 718, 287, 1004]
def b17 : List Nat := [661, 462, 637, 673, 325, 78, 958, 278, 358, 966, 5]
theorem unit17_0 : window 1009 0 8 f17 g17 a17 b17 = true := by decide
theorem unit17_8 : window 1009 8 8 f17 g17 a17 b17 = true := by decide
theorem unit17_16 : window 1009 16 5 f17 g17 a17 b17 = true := by decide
def f18 : List Nat := [655, 839, 705, 614, 683, 149, 645, 180, 778, 519, 945, 462, 26, 929, 489, 648, 0, 786, 538, 327, 104, 889, 422, 343, 579, 31, 842, 635, 491, 261, 992, 644, 340, 871, 385, 638, 187, 239, 728, 335, 16, 59, 133, 172, 486, 283, 768, 1]
def g18 : List Nat := [663, 470, 887, 305, 475, 537, 847, 39, 935, 671, 1, 967, 756, 647, 642, 280, 32, 798, 196, 438, 831, 684, 361, 361, 118, 700, 2, 420, 609, 724, 788, 145, 110, 742, 229, 684, 327, 364, 153, 795, 409, 977, 636, 755, 821, 740, 1]
def a18 : List Nat := [244, 363, 749, 759, 763, 164, 61, 571, 566, 730, 460, 544, 687, 429, 300, 71, 668, 468, 371, 91, 936, 452, 694, 409, 268, 505, 397, 781, 958, 258, 867, 583, 73, 361, 247, 381, 131, 106, 784, 429, 387, 591, 268, 803, 874, 265]
def b18 : List Nat := [389, 842, 110, 311, 108, 292, 691, 861, 214, 677, 316, 158, 849, 54, 10, 90, 131, 135, 87, 501, 233, 997, 611, 130, 222, 833, 828, 745, 743, 359, 836, 64, 187, 398, 467, 905, 157, 448, 482, 888, 363, 239, 201, 144, 73, 787, 744]
theorem unit18_0 : window 1009 0 8 f18 g18 a18 b18 = true := by decide
theorem unit18_8 : window 1009 8 8 f18 g18 a18 b18 = true := by decide
theorem unit18_16 : window 1009 16 8 f18 g18 a18 b18 = true := by decide
theorem unit18_24 : window 1009 24 8 f18 g18 a18 b18 = true := by decide
theorem unit18_32 : window 1009 32 8 f18 g18 a18 b18 = true := by decide
theorem unit18_40 : window 1009 40 8 f18 g18 a18 b18 = true := by decide
theorem unit18_48 : window 1009 48 8 f18 g18 a18 b18 = true := by decide
theorem unit18_56 : window 1009 56 8 f18 g18 a18 b18 = true := by decide
theorem unit18_64 : window 1009 64 8 f18 g18 a18 b18 = true := by decide
theorem unit18_72 : window 1009 72 8 f18 g18 a18 b18 = true := by decide
theorem unit18_80 : window 1009 80 8 f18 g18 a18 b18 = true := by decide
theorem unit18_88 : window 1009 88 5 f18 g18 a18 b18 = true := by decide
def f19 : List Nat := [345, 1]
def g19 : List Nat := [1]
def a19 : List Nat := []
def b19 : List Nat := [1]
theorem unit19_0 : window 1009 0 1 f19 g19 a19 b19 = true := by decide
def f20 : List Nat := [23, 602, 895, 620, 1]
def g20 : List Nat := [287, 496, 321, 1]
def a20 : List Nat := [59, 607, 417]
def b20 : List Nat := [382, 419, 835, 592]
theorem unit20_0 : window 1009 0 7 f20 g20 a20 b20 = true := by decide
def f21 : List Nat := [569, 736, 843, 364, 775, 218, 232, 382, 265, 88, 732, 1]
def g21 : List Nat := [724, 67, 178, 664, 810, 138, 946, 339, 535, 841, 1]
def a21 : List Nat := [387, 283, 869, 72, 910, 632, 47, 229, 672, 936]
def b21 : List Nat := [585, 654, 830, 308, 499, 324, 187, 672, 177, 452, 73]
theorem unit21_0 : window 1009 0 8 f21 g21 a21 b21 = true := by decide
theorem unit21_8 : window 1009 8 8 f21 g21 a21 b21 = true := by decide
theorem unit21_16 : window 1009 16 5 f21 g21 a21 b21 = true := by decide
def f22 : List Nat := [128, 351, 876, 641, 529, 386, 789, 262, 998, 948, 142, 215, 284, 602, 631, 27, 722, 113, 188, 618, 41, 841, 802, 676, 416, 784, 446, 598, 800, 107, 70, 681, 134, 988, 499, 307, 973, 930, 232, 154, 74, 323, 957, 146, 1]
def g22 : List Nat := [590, 237, 298, 970, 161, 281, 348, 36, 149, 43, 397, 365, 574, 293, 1, 935, 960, 530, 970, 49, 307, 9, 307, 364, 120, 130, 459, 799, 655, 212, 734, 877, 169, 330, 932, 895, 812, 176, 59, 756, 369, 191, 857, 1]
def a22 : List Nat := [877, 226, 539, 1003, 796, 584, 501, 26, 571, 622, 745, 618, 58, 1004, 75, 276, 703, 818, 105, 128, 597, 973, 71, 727, 195, 670, 734, 832, 964, 137, 497, 832, 97, 157, 307, 233, 456, 822, 785, 593, 754, 128, 921]
def b22 : List Nat := [947, 222, 906, 751, 794, 919, 966, 414, 877, 920, 240, 270, 3, 15, 939, 628, 414, 766, 736, 11, 467, 815, 438, 461, 97, 130, 765, 400, 433, 596, 96, 256, 880, 18, 477, 814, 956, 63, 703, 723, 913, 756, 871, 88]
theorem unit22_0 : window 1009 0 8 f22 g22 a22 b22 = true := by decide
theorem unit22_8 : window 1009 8 8 f22 g22 a22 b22 = true := by decide
theorem unit22_16 : window 1009 16 8 f22 g22 a22 b22 = true := by decide
theorem unit22_24 : window 1009 24 8 f22 g22 a22 b22 = true := by decide
theorem unit22_32 : window 1009 32 8 f22 g22 a22 b22 = true := by decide
theorem unit22_40 : window 1009 40 8 f22 g22 a22 b22 = true := by decide
theorem unit22_48 : window 1009 48 8 f22 g22 a22 b22 = true := by decide
theorem unit22_56 : window 1009 56 8 f22 g22 a22 b22 = true := by decide
theorem unit22_64 : window 1009 64 8 f22 g22 a22 b22 = true := by decide
theorem unit22_72 : window 1009 72 8 f22 g22 a22 b22 = true := by decide
theorem unit22_80 : window 1009 80 7 f22 g22 a22 b22 = true := by decide
def f23 : List Nat := [330, 1]
def g23 : List Nat := [1]
def a23 : List Nat := []
def b23 : List Nat := [1]
theorem unit23_0 : window 1009 0 1 f23 g23 a23 b23 = true := by decide
def f24 : List Nat := [562, 1]
def g24 : List Nat := [1]
def a24 : List Nat := []
def b24 : List Nat := [1]
theorem unit24_0 : window 1009 0 1 f24 g24 a24 b24 = true := by decide
def f25 : List Nat := [847, 1]
def g25 : List Nat := [1]
def a25 : List Nat := []
def b25 : List Nat := [1]
theorem unit25_0 : window 1009 0 1 f25 g25 a25 b25 = true := by decide
def f26 : List Nat := [518, 722, 1]
def g26 : List Nat := [533, 1]
def a26 : List Nat := [323]
def b26 : List Nat := [502, 686]
theorem unit26_0 : window 1009 0 3 f26 g26 a26 b26 = true := by decide
def f27 : List Nat := [183, 433, 747, 1]
def g27 : List Nat := [374, 259, 1]
def a27 : List Nat := [982, 622]
def b27 : List Nat := [283, 200, 387]
theorem unit27_0 : window 1009 0 5 f27 g27 a27 b27 = true := by decide
def f28 : List Nat := [494, 250, 160, 375, 1]
def g28 : List Nat := [446, 588, 651, 1]
def a28 : List Nat := [305, 809, 435]
def b28 : List Nat := [868, 612, 189, 574]
theorem unit28_0 : window 1009 0 7 f28 g28 a28 b28 = true := by decide
def f29 : List Nat := [68, 1007, 541, 53, 107, 1]
def g29 : List Nat := [782, 491, 923, 383, 1]
def a29 : List Nat := [266, 467, 141, 590]
def b29 : List Nat := [982, 737, 414, 250, 419]
theorem unit29_0 : window 1009 0 8 f29 g29 a29 b29 = true := by decide
theorem unit29_8 : window 1009 8 1 f29 g29 a29 b29 = true := by decide
def f30 : List Nat := [500, 38, 54, 421, 2, 683, 141, 862, 559, 289, 547, 539, 713, 912, 1]
def g30 : List Nat := [3, 527, 914, 722, 295, 853, 111, 232, 58, 586, 594, 364, 707, 1]
def a30 : List Nat := [275, 760, 284, 487, 34, 541, 664, 536, 506, 271, 642, 619, 542]
def b30 : List Nat := [581, 194, 102, 609, 605, 970, 316, 17, 200, 90, 536, 215, 270, 467]
theorem unit30_0 : window 1009 0 8 f30 g30 a30 b30 = true := by decide
theorem unit30_8 : window 1009 8 8 f30 g30 a30 b30 = true := by decide
theorem unit30_16 : window 1009 16 8 f30 g30 a30 b30 = true := by decide
theorem unit30_24 : window 1009 24 3 f30 g30 a30 b30 = true := by decide
def f31 : List Nat := [825, 364, 708, 328, 835, 699, 367, 392, 653, 281, 58, 825, 118, 129, 797, 437, 973, 5, 87, 334, 24, 921, 869, 805, 494, 757, 753, 827, 115, 1]
def g31 : List Nat := [808, 506, 762, 75, 876, 680, 519, 893, 789, 609, 733, 550, 298, 844, 979, 17, 94, 755, 120, 840, 20, 570, 246, 555, 827, 204, 523, 8, 1]
def a31 : List Nat := [157, 848, 191, 107, 921, 668, 615, 493, 298, 17, 337, 949, 388, 506, 259, 414, 964, 59, 925, 35, 1, 322, 857, 675, 886, 118, 851, 235]
def b31 : List Nat := [544, 496, 983, 208, 638, 158, 339, 29, 2, 799, 59, 498, 945, 355, 584, 961, 892, 873, 142, 1008, 781, 52, 131, 318, 829, 339, 203, 238, 774]
theorem unit31_0 : window 1009 0 8 f31 g31 a31 b31 = true := by decide
theorem unit31_8 : window 1009 8 8 f31 g31 a31 b31 = true := by decide
theorem unit31_16 : window 1009 16 8 f31 g31 a31 b31 = true := by decide
theorem unit31_24 : window 1009 24 8 f31 g31 a31 b31 = true := by decide
theorem unit31_32 : window 1009 32 8 f31 g31 a31 b31 = true := by decide
theorem unit31_40 : window 1009 40 8 f31 g31 a31 b31 = true := by decide
theorem unit31_48 : window 1009 48 8 f31 g31 a31 b31 = true := by decide
theorem unit31_56 : window 1009 56 1 f31 g31 a31 b31 = true := by decide
def f32 : List Nat := [548, 1]
def g32 : List Nat := [1]
def a32 : List Nat := []
def b32 : List Nat := [1]
theorem unit32_0 : window 1009 0 1 f32 g32 a32 b32 = true := by decide
def f33 : List Nat := [387, 349, 1]
def g33 : List Nat := [172, 1]
def a33 : List Nat := [919]
def b33 : List Nat := [795, 90]
theorem unit33_0 : window 1009 0 3 f33 g33 a33 b33 = true := by decide
def f34 : List Nat := [672, 652, 345, 548, 600, 761, 735, 750, 526, 133, 493, 244, 728, 553, 614, 959, 97, 614, 579, 53, 409, 315, 550, 184, 802, 198, 684, 127, 914, 431, 104, 848, 852, 615, 566, 213, 566, 795, 928, 313, 767, 907, 688, 750, 909, 823, 355, 995, 321, 233, 351, 921, 473, 512, 936, 483, 548, 76, 686, 452, 312, 251, 739, 889, 694, 491, 284, 752, 154, 981, 533, 550, 738, 180, 984, 105, 148, 408, 890, 814, 84, 130, 168, 861, 537, 184, 516, 320, 869, 437, 922, 533, 378, 251, 858, 470, 560, 606, 901, 619, 566, 405, 936, 302, 371, 878, 467, 1]
def g34 : List Nat := [647, 556, 707, 917, 539, 462, 959, 261, 696, 607, 331, 318, 315, 598, 311, 934, 846, 700, 753, 648, 5, 748, 108, 27, 751, 625, 471, 355, 740, 500, 608, 94, 813, 751, 923, 177, 297, 580, 153, 82, 926, 688, 229, 250, 573, 224, 728, 952, 331, 280, 713, 535, 671, 383, 159, 951, 928, 102, 145, 340, 999, 657, 207, 875, 34, 17, 830, 650, 109, 585, 620, 195, 106, 742, 258, 359, 364, 152, 365, 602, 481, 844, 904, 233, 227, 291, 29, 839, 460, 454, 587, 154, 19, 951, 604, 503, 598, 125, 187, 363, 992, 331, 423, 442, 112, 190, 1]
def a34 : List Nat := [269, 651, 476, 930, 268, 635, 827, 819, 844, 612, 70, 559, 393, 579, 635, 142, 412, 372, 238, 409, 182, 1004, 818, 679, 205, 523, 50, 489, 758, 6, 734, 936, 605, 273, 622, 199, 701, 111, 149, 382, 198, 439, 403, 770, 541, 773, 877, 681, 320, 448, 883, 134, 935, 902, 623, 78, 858, 339, 853, 899, 25, 160, 469, 886, 773, 354, 856, 586, 224, 267, 808, 268, 962, 816, 859, 460, 625, 208, 582, 707, 714, 76, 428, 680, 107, 216, 956, 562, 204, 141, 25, 478, 210, 189, 700, 623, 642, 868, 27, 296, 287, 96, 201, 999, 739, 550]
def b34 : List Nat := [753, 157, 490, 538, 542, 480, 238, 113, 138, 556, 676, 171, 715, 441, 143, 494, 730, 667, 546, 222, 904, 260, 55, 6, 795, 3, 67, 211, 410, 985, 236, 1001, 459, 801, 274, 811, 583, 293, 902, 939, 277, 413, 717, 565, 647, 570, 670, 923, 389, 236, 159, 315, 599, 424, 444, 289, 605, 314, 701, 926, 935, 154, 721, 617, 141, 313, 694, 839, 262, 381, 237, 878, 63, 854, 866, 891, 674, 684, 953, 609, 386, 972, 949, 207, 435, 118, 994, 337, 444, 652, 771, 842, 474, 867, 943, 540, 203, 485, 177, 397, 273, 865, 222, 887, 904, 279, 459]
theorem unit34_0 : window 1009 0 8 f34 g34 a34 b34 = true := by decide
theorem unit34_8 : window 1009 8 8 f34 g34 a34 b34 = true := by decide
theorem unit34_16 : window 1009 16 8 f34 g34 a34 b34 = true := by decide
theorem unit34_24 : window 1009 24 8 f34 g34 a34 b34 = true := by decide
theorem unit34_32 : window 1009 32 8 f34 g34 a34 b34 = true := by decide
theorem unit34_40 : window 1009 40 8 f34 g34 a34 b34 = true := by decide
theorem unit34_48 : window 1009 48 8 f34 g34 a34 b34 = true := by decide
theorem unit34_56 : window 1009 56 8 f34 g34 a34 b34 = true := by decide
theorem unit34_64 : window 1009 64 8 f34 g34 a34 b34 = true := by decide
theorem unit34_72 : window 1009 72 8 f34 g34 a34 b34 = true := by decide
theorem unit34_80 : window 1009 80 8 f34 g34 a34 b34 = true := by decide
theorem unit34_88 : window 1009 88 8 f34 g34 a34 b34 = true := by decide
theorem unit34_96 : window 1009 96 8 f34 g34 a34 b34 = true := by decide
theorem unit34_104 : window 1009 104 8 f34 g34 a34 b34 = true := by decide
theorem unit34_112 : window 1009 112 8 f34 g34 a34 b34 = true := by decide
theorem unit34_120 : window 1009 120 8 f34 g34 a34 b34 = true := by decide
theorem unit34_128 : window 1009 128 8 f34 g34 a34 b34 = true := by decide
theorem unit34_136 : window 1009 136 8 f34 g34 a34 b34 = true := by decide
theorem unit34_144 : window 1009 144 8 f34 g34 a34 b34 = true := by decide
theorem unit34_152 : window 1009 152 8 f34 g34 a34 b34 = true := by decide
theorem unit34_160 : window 1009 160 8 f34 g34 a34 b34 = true := by decide
theorem unit34_168 : window 1009 168 8 f34 g34 a34 b34 = true := by decide
theorem unit34_176 : window 1009 176 8 f34 g34 a34 b34 = true := by decide
theorem unit34_184 : window 1009 184 8 f34 g34 a34 b34 = true := by decide
theorem unit34_192 : window 1009 192 8 f34 g34 a34 b34 = true := by decide
theorem unit34_200 : window 1009 200 8 f34 g34 a34 b34 = true := by decide
theorem unit34_208 : window 1009 208 5 f34 g34 a34 b34 = true := by decide
end RKCert.Portable.SDIRK9ThirdFifthMatchedEarlier
end
