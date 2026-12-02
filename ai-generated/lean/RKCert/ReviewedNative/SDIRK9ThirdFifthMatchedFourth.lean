module

public import Init

set_option maxRecDepth 32768

/-! Every nonconstant residue-field veto has a finite polynomial Bézout receipt.
    The physical projection and field transfer are source proofs. -/
@[expose] public section
namespace RKCert.Portable.SDIRK9ThirdFifthMatchedFourth
def value (f : List Nat) (x p : Nat) : Nat := f.foldr (fun a v => (a+x*v)%p) 0
def window (p lo n : Nat) (f g a b : List Nat) : Bool :=
  (List.range n).all fun i =>
    let x := lo+i
    (value f x p*value a x p+value g x p*value b x p)%p == 1
def f0 : List Nat := [192, 91, 1]
def g0 : List Nat := [107, 1]
def a0 : List Nat := [134]
def b0 : List Nat := [47, 99]
theorem unit0_0 : window 233 0 3 f0 g0 a0 b0 = true := by decide
def f1 : List Nat := [197, 26, 148, 16, 1]
def g1 : List Nat := [129, 165, 208, 1]
def a1 : List Nat := [60, 168, 52]
def b1 : List Nat := [89, 51, 30, 181]
theorem unit1_0 : window 233 0 7 f1 g1 a1 b1 = true := by decide
def f2 : List Nat := [214, 107, 17, 35, 4, 156, 0, 89, 13, 1]
def g2 : List Nat := [30, 207, 10, 190, 20, 210, 210, 118, 1]
def a2 : List Nat := [90, 139, 88, 80, 218, 187, 73, 144]
def b2 : List Nat := [158, 36, 70, 100, 81, 129, 125, 135, 89]
theorem unit2_0 : window 233 0 8 f2 g2 a2 b2 = true := by decide
theorem unit2_8 : window 233 8 8 f2 g2 a2 b2 = true := by decide
theorem unit2_16 : window 233 16 1 f2 g2 a2 b2 = true := by decide
def f3 : List Nat := [199, 96, 213, 159, 127, 25, 25, 186, 101, 168, 35, 88, 60, 162, 4, 71, 171, 41, 109, 159, 180, 3, 75, 213, 159, 182, 25, 178, 169, 184, 169, 199, 76, 10, 62, 109, 175, 18, 99, 206, 53, 205, 151, 115, 232, 127, 149, 82, 119, 40, 68, 179, 80, 47, 75, 174, 157, 129, 111, 230, 20, 103, 107, 222, 188, 61, 131, 33, 125, 71, 2, 17, 167, 219, 51, 164, 15, 202, 5, 58, 164, 209, 74, 179, 127, 37, 182, 13, 104, 200, 12, 107, 83, 164, 76, 43, 68, 191, 167, 164, 131, 66, 47, 48, 40, 1]
def g3 : List Nat := [209, 228, 150, 97, 39, 178, 158, 154, 161, 66, 7, 214, 148, 38, 98, 82, 12, 51, 228, 140, 205, 180, 220, 116, 97, 48, 77, 191, 35, 172, 158, 128, 149, 165, 36, 101, 185, 172, 39, 207, 64, 92, 29, 153, 215, 193, 4, 227, 140, 9, 114, 66, 68, 225, 40, 162, 23, 42, 194, 36, 171, 16, 116, 63, 87, 38, 52, 108, 22, 231, 118, 33, 188, 182, 95, 123, 192, 200, 115, 216, 12, 1, 148, 45, 136, 157, 36, 211, 99, 156, 214, 25, 99, 180, 6, 168, 224, 191, 197, 102, 118, 180, 214, 27, 1]
def a3 : List Nat := [112, 15, 172, 24, 71, 62, 35, 199, 13, 65, 102, 51, 219, 231, 168, 120, 119, 63, 200, 28, 123, 47, 150, 66, 112, 168, 192, 84, 201, 104, 149, 208, 222, 173, 37, 77, 8, 135, 90, 114, 153, 219, 173, 218, 159, 1, 8, 209, 12, 116, 211, 88, 1, 87, 127, 128, 56, 168, 73, 5, 8, 9, 185, 88, 73, 19, 179, 171, 117, 20, 90, 166, 214, 84, 110, 150, 156, 166, 41, 93, 79, 225, 179, 106, 176, 38, 156, 82, 104, 168, 174, 203, 138, 59, 64, 8, 97, 198, 31, 185, 167, 35, 228, 85]
def b3 : List Nat := [84, 118, 204, 88, 191, 205, 83, 28, 198, 6, 91, 159, 5, 67, 179, 82, 84, 121, 35, 194, 26, 222, 23, 215, 198, 24, 148, 17, 119, 73, 74, 38, 86, 217, 126, 123, 145, 128, 230, 186, 86, 200, 83, 159, 169, 90, 223, 48, 66, 164, 166, 89, 122, 69, 66, 172, 133, 154, 161, 163, 9, 209, 67, 223, 164, 105, 102, 133, 99, 70, 113, 70, 78, 145, 9, 39, 61, 54, 86, 177, 182, 106, 80, 189, 143, 30, 150, 21, 64, 124, 181, 150, 51, 141, 67, 167, 206, 70, 52, 157, 161, 72, 171, 65, 148]
theorem unit3_0 : window 233 0 8 f3 g3 a3 b3 = true := by decide
theorem unit3_8 : window 233 8 8 f3 g3 a3 b3 = true := by decide
theorem unit3_16 : window 233 16 8 f3 g3 a3 b3 = true := by decide
theorem unit3_24 : window 233 24 8 f3 g3 a3 b3 = true := by decide
theorem unit3_32 : window 233 32 8 f3 g3 a3 b3 = true := by decide
theorem unit3_40 : window 233 40 8 f3 g3 a3 b3 = true := by decide
theorem unit3_48 : window 233 48 8 f3 g3 a3 b3 = true := by decide
theorem unit3_56 : window 233 56 8 f3 g3 a3 b3 = true := by decide
theorem unit3_64 : window 233 64 8 f3 g3 a3 b3 = true := by decide
theorem unit3_72 : window 233 72 8 f3 g3 a3 b3 = true := by decide
theorem unit3_80 : window 233 80 8 f3 g3 a3 b3 = true := by decide
theorem unit3_88 : window 233 88 8 f3 g3 a3 b3 = true := by decide
theorem unit3_96 : window 233 96 8 f3 g3 a3 b3 = true := by decide
theorem unit3_104 : window 233 104 8 f3 g3 a3 b3 = true := by decide
theorem unit3_112 : window 233 112 8 f3 g3 a3 b3 = true := by decide
theorem unit3_120 : window 233 120 8 f3 g3 a3 b3 = true := by decide
theorem unit3_128 : window 233 128 8 f3 g3 a3 b3 = true := by decide
theorem unit3_136 : window 233 136 8 f3 g3 a3 b3 = true := by decide
theorem unit3_144 : window 233 144 8 f3 g3 a3 b3 = true := by decide
theorem unit3_152 : window 233 152 8 f3 g3 a3 b3 = true := by decide
theorem unit3_160 : window 233 160 8 f3 g3 a3 b3 = true := by decide
theorem unit3_168 : window 233 168 8 f3 g3 a3 b3 = true := by decide
theorem unit3_176 : window 233 176 8 f3 g3 a3 b3 = true := by decide
theorem unit3_184 : window 233 184 8 f3 g3 a3 b3 = true := by decide
theorem unit3_192 : window 233 192 8 f3 g3 a3 b3 = true := by decide
theorem unit3_200 : window 233 200 8 f3 g3 a3 b3 = true := by decide
theorem unit3_208 : window 233 208 1 f3 g3 a3 b3 = true := by decide
def f4 : List Nat := [817, 936, 1]
def g4 : List Nat := [638, 1]
def a4 : List Nat := [933]
def b4 : List Nat := [450, 76]
theorem unit4_0 : window 1009 0 3 f4 g4 a4 b4 = true := by decide
def f5 : List Nat := [657, 363, 618, 670, 1]
def g5 : List Nat := [838, 638, 171, 1]
def a5 : List Nat := [772, 919, 618]
def b5 : List Nat := [954, 958, 462, 391]
theorem unit5_0 : window 1009 0 7 f5 g5 a5 b5 = true := by decide
def f6 : List Nat := [766, 936, 705, 380, 509, 262, 251, 900, 401, 4, 3, 398, 843, 204, 277, 112, 722, 50, 791, 792, 32, 434, 339, 337, 595, 702, 700, 409, 596, 44, 404, 478, 181, 953, 187, 922, 981, 909, 597, 32, 924, 949, 710, 378, 1]
def g6 : List Nat := [937, 257, 317, 206, 362, 439, 732, 538, 538, 158, 507, 134, 38, 505, 834, 84, 601, 369, 442, 325, 297, 695, 407, 574, 694, 50, 554, 289, 715, 917, 693, 481, 605, 233, 867, 370, 268, 7, 423, 838, 976, 389, 382, 1]
def a6 : List Nat := [286, 48, 598, 816, 292, 319, 67, 977, 826, 509, 941, 701, 874, 278, 176, 868, 890, 504, 128, 539, 479, 870, 583, 664, 156, 820, 907, 985, 500, 332, 366, 11, 270, 392, 72, 466, 912, 40, 965, 174, 418, 873, 329]
def b6 : List Nat := [310, 94, 528, 179, 80, 405, 567, 548, 73, 218, 27, 940, 378, 6, 17, 663, 695, 335, 891, 507, 609, 318, 621, 383, 722, 940, 641, 427, 183, 831, 335, 55, 225, 474, 980, 996, 438, 49, 94, 150, 21, 153, 443, 680]
theorem unit6_0 : window 1009 0 8 f6 g6 a6 b6 = true := by decide
theorem unit6_8 : window 1009 8 8 f6 g6 a6 b6 = true := by decide
theorem unit6_16 : window 1009 16 8 f6 g6 a6 b6 = true := by decide
theorem unit6_24 : window 1009 24 8 f6 g6 a6 b6 = true := by decide
theorem unit6_32 : window 1009 32 8 f6 g6 a6 b6 = true := by decide
theorem unit6_40 : window 1009 40 8 f6 g6 a6 b6 = true := by decide
theorem unit6_48 : window 1009 48 8 f6 g6 a6 b6 = true := by decide
theorem unit6_56 : window 1009 56 8 f6 g6 a6 b6 = true := by decide
theorem unit6_64 : window 1009 64 8 f6 g6 a6 b6 = true := by decide
theorem unit6_72 : window 1009 72 8 f6 g6 a6 b6 = true := by decide
theorem unit6_80 : window 1009 80 7 f6 g6 a6 b6 = true := by decide
def f7 : List Nat := [397, 418, 797, 310, 184, 15, 142, 139, 727, 230, 66, 406, 241, 426, 947, 713, 742, 20, 142, 425, 755, 341, 263, 408, 182, 363, 391, 74, 528, 567, 369, 772, 490, 680, 847, 724, 438, 370, 189, 368, 272, 976, 599, 172, 425, 667, 1000, 23, 173, 253, 488, 367, 744, 134, 524, 588, 383, 506, 841, 204, 995, 693, 78, 1005, 204, 42, 955, 690, 791, 707, 1]
def g7 : List Nat := [822, 819, 0, 991, 810, 128, 657, 329, 62, 870, 468, 611, 752, 272, 753, 795, 168, 225, 817, 556, 966, 770, 17, 611, 741, 901, 203, 386, 680, 225, 951, 146, 525, 410, 815, 438, 740, 849, 618, 841, 246, 603, 366, 870, 165, 577, 380, 380, 974, 850, 152, 328, 958, 452, 63, 796, 828, 818, 247, 329, 253, 850, 905, 856, 917, 434, 147, 414, 374, 1]
def a7 : List Nat := [112, 168, 970, 756, 61, 962, 893, 808, 483, 9, 851, 124, 389, 850, 26, 630, 996, 719, 824, 46, 610, 10, 959, 905, 354, 747, 76, 208, 979, 283, 886, 393, 529, 369, 813, 454, 94, 349, 370, 127, 15, 611, 844, 890, 58, 578, 870, 701, 702, 287, 78, 185, 16, 75, 855, 989, 136, 528, 756, 693, 869, 99, 171, 636, 678, 604, 746, 302, 711]
def b7 : List Nat := [200, 161, 477, 394, 933, 813, 372, 178, 58, 788, 490, 42, 675, 151, 23, 572, 214, 868, 365, 508, 671, 216, 196, 621, 839, 544, 463, 147, 947, 95, 726, 58, 137, 676, 227, 195, 287, 480, 577, 649, 23, 287, 493, 875, 75, 326, 0, 578, 667, 606, 217, 531, 829, 474, 634, 497, 834, 811, 30, 617, 682, 359, 856, 793, 517, 284, 59, 466, 50, 298]
theorem unit7_0 : window 1009 0 8 f7 g7 a7 b7 = true := by decide
theorem unit7_8 : window 1009 8 8 f7 g7 a7 b7 = true := by decide
theorem unit7_16 : window 1009 16 8 f7 g7 a7 b7 = true := by decide
theorem unit7_24 : window 1009 24 8 f7 g7 a7 b7 = true := by decide
theorem unit7_32 : window 1009 32 8 f7 g7 a7 b7 = true := by decide
theorem unit7_40 : window 1009 40 8 f7 g7 a7 b7 = true := by decide
theorem unit7_48 : window 1009 48 8 f7 g7 a7 b7 = true := by decide
theorem unit7_56 : window 1009 56 8 f7 g7 a7 b7 = true := by decide
theorem unit7_64 : window 1009 64 8 f7 g7 a7 b7 = true := by decide
theorem unit7_72 : window 1009 72 8 f7 g7 a7 b7 = true := by decide
theorem unit7_80 : window 1009 80 8 f7 g7 a7 b7 = true := by decide
theorem unit7_88 : window 1009 88 8 f7 g7 a7 b7 = true := by decide
theorem unit7_96 : window 1009 96 8 f7 g7 a7 b7 = true := by decide
theorem unit7_104 : window 1009 104 8 f7 g7 a7 b7 = true := by decide
theorem unit7_112 : window 1009 112 8 f7 g7 a7 b7 = true := by decide
theorem unit7_120 : window 1009 120 8 f7 g7 a7 b7 = true := by decide
theorem unit7_128 : window 1009 128 8 f7 g7 a7 b7 = true := by decide
theorem unit7_136 : window 1009 136 3 f7 g7 a7 b7 = true := by decide
end RKCert.Portable.SDIRK9ThirdFifthMatchedFourth
end
