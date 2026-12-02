module

public import Init

set_option maxRecDepth 32768

/-! Every signed-parameter times quartic residue veto has a finite polynomial Bézout receipt.
    The physical projection and field transfer are source proofs. -/
@[expose] public section
namespace RKCert.Portable.SDIRK9ThirdSecondPairCurve
def value (f : List Nat) (x p : Nat) : Nat := f.foldr (fun a v => (a+x*v)%p) 0
def window (p lo n : Nat) (f g a b : List Nat) : Bool :=
  (List.range n).all fun i =>
    let x := lo+i
    (value f x p*value a x p+value g x p*value b x p)%p == 1
def f0 : List Nat := [182, 156, 1]
def g0 : List Nat := [127, 1]
def a0 : List Nat := [194]
def b0 : List Nat := [199, 39]
theorem unit0_0 : window 233 0 3 f0 g0 a0 b0 = true := by decide
def f1 : List Nat := [2, 183, 84, 142, 191, 206, 1]
def g1 : List Nat := [185, 167, 36, 163, 60, 1]
def a1 : List Nat := [84, 66, 227, 24, 175]
def b1 : List Nat := [86, 30, 43, 83, 56, 58]
theorem unit1_0 : window 233 0 8 f1 g1 a1 b1 = true := by decide
theorem unit1_8 : window 233 8 3 f1 g1 a1 b1 = true := by decide
def f2 : List Nat := [77, 52, 197, 154, 72, 203, 57, 102, 1]
def g2 : List Nat := [211, 45, 32, 190, 152, 12, 136, 1]
def a2 : List Nat := [69, 157, 135, 1, 196, 56, 195]
def b2 : List Nat := [72, 2, 24, 174, 156, 186, 50, 38]
theorem unit2_0 : window 233 0 8 f2 g2 a2 b2 = true := by decide
theorem unit2_8 : window 233 8 7 f2 g2 a2 b2 = true := by decide
def f3 : List Nat := [211, 209, 203, 127, 209, 176, 64, 76, 118, 202, 23, 45, 96, 18, 115, 69, 1]
def g3 : List Nat := [159, 93, 227, 111, 34, 35, 221, 40, 65, 55, 46, 33, 92, 215, 178, 1]
def a3 : List Nat := [226, 64, 99, 46, 191, 142, 37, 125, 89, 158, 169, 181, 168, 96, 207]
def b3 : List Nat := [43, 116, 202, 30, 102, 2, 144, 210, 69, 176, 133, 130, 183, 14, 99, 26]
theorem unit3_0 : window 233 0 8 f3 g3 a3 b3 = true := by decide
theorem unit3_8 : window 233 8 8 f3 g3 a3 b3 = true := by decide
theorem unit3_16 : window 233 16 8 f3 g3 a3 b3 = true := by decide
theorem unit3_24 : window 233 24 7 f3 g3 a3 b3 = true := by decide
def f4 : List Nat := [79, 84, 94, 5, 93, 127, 135, 172, 27, 23, 180, 6, 1, 174, 71, 98, 147, 187, 164, 120, 49, 157, 73, 13, 79, 222, 141, 189, 1]
def g4 : List Nat := [110, 129, 144, 6, 9, 178, 24, 211, 43, 164, 131, 33, 196, 190, 197, 112, 218, 33, 43, 90, 20, 146, 89, 157, 33, 1, 32, 1]
def a4 : List Nat := [84, 219, 179, 31, 97, 144, 78, 215, 49, 94, 7, 29, 230, 124, 11, 158, 44, 107, 76, 40, 197, 190, 83, 214, 1, 167, 228]
def b4 : List Nat := [35, 212, 73, 73, 138, 221, 181, 215, 2, 2, 0, 212, 161, 60, 224, 218, 73, 110, 111, 232, 168, 46, 231, 149, 108, 154, 152, 5]
theorem unit4_0 : window 233 0 8 f4 g4 a4 b4 = true := by decide
theorem unit4_8 : window 233 8 8 f4 g4 a4 b4 = true := by decide
theorem unit4_16 : window 233 16 8 f4 g4 a4 b4 = true := by decide
theorem unit4_24 : window 233 24 8 f4 g4 a4 b4 = true := by decide
theorem unit4_32 : window 233 32 8 f4 g4 a4 b4 = true := by decide
theorem unit4_40 : window 233 40 8 f4 g4 a4 b4 = true := by decide
theorem unit4_48 : window 233 48 7 f4 g4 a4 b4 = true := by decide
def f5 : List Nat := [521, 1]
def g5 : List Nat := [1]
def a5 : List Nat := []
def b5 : List Nat := [1]
theorem unit5_0 : window 1009 0 1 f5 g5 a5 b5 = true := by decide
def f6 : List Nat := [652, 1]
def g6 : List Nat := [1]
def a6 : List Nat := []
def b6 : List Nat := [1]
theorem unit6_0 : window 1009 0 1 f6 g6 a6 b6 = true := by decide
def f7 : List Nat := [921, 426, 834, 321, 214, 380, 790, 190, 394, 1]
def g7 : List Nat := [122, 570, 561, 405, 997, 772, 883, 917, 1]
def a7 : List Nat := [870, 145, 211, 146, 311, 959, 614, 514]
def b7 : List Nat := [305, 1001, 149, 429, 960, 25, 360, 823, 495]
theorem unit7_0 : window 1009 0 8 f7 g7 a7 b7 = true := by decide
theorem unit7_8 : window 1009 8 8 f7 g7 a7 b7 = true := by decide
theorem unit7_16 : window 1009 16 1 f7 g7 a7 b7 = true := by decide
def f8 : List Nat := [709, 286, 336, 676, 389, 635, 28, 541, 938, 103, 439, 619, 655, 796, 96, 631, 325, 70, 467, 1000, 776, 780, 861, 511, 624, 948, 142, 225, 130, 917, 6, 145, 655, 724, 944, 150, 895, 706, 51, 129, 974, 510, 184, 4, 979, 882, 863, 70, 6, 1]
def g8 : List Nat := [325, 963, 793, 229, 26, 216, 386, 48, 282, 755, 685, 669, 630, 665, 924, 569, 962, 328, 978, 762, 639, 470, 874, 695, 825, 31, 380, 1004, 496, 772, 926, 372, 93, 971, 457, 107, 412, 169, 953, 45, 773, 821, 395, 139, 665, 286, 360, 865, 1]
def a8 : List Nat := [876, 273, 335, 23, 294, 637, 434, 869, 224, 205, 984, 363, 453, 834, 453, 693, 78, 221, 832, 856, 243, 558, 215, 479, 498, 282, 467, 865, 1004, 860, 309, 318, 411, 872, 203, 394, 325, 588, 555, 669, 179, 187, 100, 362, 181, 917, 31, 729]
def b8 : List Nat := [998, 917, 953, 594, 270, 951, 927, 510, 645, 253, 771, 229, 409, 454, 376, 551, 976, 211, 547, 286, 94, 410, 265, 365, 388, 876, 351, 372, 76, 385, 319, 150, 333, 39, 594, 184, 383, 557, 460, 441, 697, 152, 414, 682, 253, 977, 61, 600, 280]
theorem unit8_0 : window 1009 0 8 f8 g8 a8 b8 = true := by decide
theorem unit8_8 : window 1009 8 8 f8 g8 a8 b8 = true := by decide
theorem unit8_16 : window 1009 16 8 f8 g8 a8 b8 = true := by decide
theorem unit8_24 : window 1009 24 8 f8 g8 a8 b8 = true := by decide
theorem unit8_32 : window 1009 32 8 f8 g8 a8 b8 = true := by decide
theorem unit8_40 : window 1009 40 8 f8 g8 a8 b8 = true := by decide
theorem unit8_48 : window 1009 48 8 f8 g8 a8 b8 = true := by decide
theorem unit8_56 : window 1009 56 8 f8 g8 a8 b8 = true := by decide
theorem unit8_64 : window 1009 64 8 f8 g8 a8 b8 = true := by decide
theorem unit8_72 : window 1009 72 8 f8 g8 a8 b8 = true := by decide
theorem unit8_80 : window 1009 80 8 f8 g8 a8 b8 = true := by decide
theorem unit8_88 : window 1009 88 8 f8 g8 a8 b8 = true := by decide
theorem unit8_96 : window 1009 96 1 f8 g8 a8 b8 = true := by decide
theorem degreeBound : (240*21+60*19-870 : Nat) = 5310 := by decide
end RKCert.Portable.SDIRK9ThirdSecondPairCurve
end
